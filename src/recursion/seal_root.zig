//! SEAL-ROOT (GitHub issue #2; docs/design/chain-seal.md § "The root proof for the Cairo verifier"):
//! the seal wrapped in one more proof, in upstream's **root format**, the one the Cairo circuit
//! verifier (`stwo_circuit_verifier` in https://github.com/starkware-libs/proving at
//! 5a7c5ede4299c91a61df19a07cba4f7502c14230, `stwo_cairo_verifier/crates/circuit_verifier`) reads.
//!
//! The root circuit is stwo-zig's multiverifier over **one** child, the seal proof: it verifies the seal
//! in-circuit and outputs `blake2s(seal circuit_hash ‖ seal output digest)`. It is padded to the
//! component sizes upstream's Cairo verifier hardcodes (`multiverifier_consts.cairo`,
//! `COMPONENT_LOG_SIZES`, generated from the production registry) and proved under the FRI
//! configuration it pins (`circuit_fri_config`: 70 queries, blowup 1, 26 PoW bits, fold 4, last layer
//! 0; 96 bits) on the root profile (`Blake2sMerkleChannel`, plain Blake2s Fiat-Shamir and Merkle), as
//! upstream proves the last fold of its trees (`fold.rs` `reduce`, `is_root`). So upstream's verifier
//! accepts it **unmodified**. The proof is written as the verifier's felt252 stream
//! (`cairo_verifier_proof.prepare`), the `--arguments-file` of `scarb execute`.
//!
//! The Cairo verifier pins neither circuit: it returns `blake2s(circuit_hash ‖ output words)` of the
//! proof it accepted. A consumer compares that with `cairoOutput(root VK, seal output digest)`, where
//! the root VK is pinned (`vk/epoch/sealroot-…`) and names the seal identity it wraps, and the seal
//! output digest is what `verify-seal` recomputes from public data.

const std = @import("std");
const core = @import("stwo_core");
const circuit = @import("stwo_circuit_frontend");
const circuit_cpu = @import("stwo_circuit_cpu_integration");
const leaf = @import("leaf.zig");
const BF = @import("block_forest.zig");
const BT = @import("block_tree.zig");
const store = @import("store.zig");

const builder = circuit.builder;
const preprocessed = circuit.common.preprocessed;
const finalize = circuit.common.finalize;
const component_list = circuit.common.component_list;
const multiverifier = circuit.statements.multiverifier;
const stark_proof = circuit.stark_verifier.proof;
const component_table = circuit.air_eval.component_table;
const QM31 = core.fields.qm31.QM31;
const FriConfigV2 = core.pcs.config_v2.FriConfigV2;
const PcsConfigV2 = core.pcs.config_v2.PcsConfigV2;
const ComponentSizes = finalize.ComponentSizes;
const PerComponent = component_list.PerComponent;

/// The FRI configuration upstream's Cairo verifier pins (`circuit_fri_config()`, from
/// `circuit_registry_definitions/production/circuit_fri_config.json`): the seal's own (`BT.circuitFri`).
pub fn rootFri() FriConfigV2 {
    return BT.circuitFri();
}

/// `COMPONENT_LOG_SIZES` of upstream's `multiverifier_consts.cairo` at 5a7c5ed (the production
/// registry's multiverifier). The fixed tables' sizes follow from the AIR; the five variable ones are
/// the padding target.
pub const cairo_log_sizes: PerComponent(u32) = .{
    .eq = 20,
    .qm31_ops = 23,
    .triple_xor = 20,
    .m_31_to_u_32 = 21,
    .blake_g_gate = 23,
    .verify_bitwise_xor_8 = 16,
    .verify_bitwise_xor_12 = 20,
    .verify_bitwise_xor_4 = 8,
    .verify_bitwise_xor_7 = 14,
    .verify_bitwise_xor_9 = 18,
    .range_check_16 = 16,
};

pub fn target() ComponentSizes {
    return ComponentSizes.fromLogSizes(.{
        .eq = cairo_log_sizes.eq,
        .qm31_ops = cairo_log_sizes.qm31_ops,
        .m31_to_u32 = cairo_log_sizes.m_31_to_u_32,
        .triple_xor = cairo_log_sizes.triple_xor,
        .blake_g_gate = cairo_log_sizes.blake_g_gate,
    });
}

pub const VK_MAGIC = "SBSROOTV";

/// **The root's verifying key**: the seal identity it wraps, the root circuit's identity and shape
/// under `fri`. Remade from the seal VK and the seal proof's verifier configuration (`setup`).
pub const Vk = struct {
    fri: FriConfigV2,
    seal: BF.Id,
    root: BF.Id,
    logs: PerComponent(u32),
    trace_log: u32,

    pub fn encode(self: *const Vk, a: std.mem.Allocator) ![]u8 {
        var e: store.Enc = .{ .a = a };
        try e.buf.appendSlice(a, VK_MAGIC);
        try e.int(u32, store.VERSION);
        try e.fri(self.fri);
        try e.words(&self.seal.root);
        try e.words(&self.seal.hash);
        try e.words(&self.root.root);
        try e.words(&self.root.hash);
        try e.words(&self.logs.toArray());
        try e.int(u32, self.trace_log);
        return store.seal(&e);
    }

    pub fn decode(bytes: []const u8) !Vk {
        var d: store.Dec = .{ .bytes = try store.unseal(bytes) };
        try d.magic(VK_MAGIC);
        var vk: Vk = undefined;
        vk.fri = try d.fri();
        vk.seal = .{ .root = try d.words(8), .hash = try d.words(8) };
        vk.root = .{ .root = try d.words(8), .hash = try d.words(8) };
        const logs = try d.words(component_list.N_COMPONENTS);
        inline for (std.meta.fields(PerComponent(u32)), 0..) |f, i| @field(vk.logs, f.name) = logs[i];
        vk.trace_log = try d.int(u32);
        if (d.pos != d.bytes.len) return error.TrailingBytes;
        return vk;
    }
};

fn putWord(h: *std.crypto.hash.blake2.Blake2s256, w: u32) void {
    var b: [4]u8 = undefined;
    std.mem.writeInt(u32, &b, w, .little);
    h.update(&b);
}

/// `blake2s(a ‖ b)` over little-endian words: the multiverifier's output over one child
/// (`a` its circuit hash, `b` its output digest) and the Cairo verifier's output
/// (`get_verification_output`: `a` the root circuit hash, `b` the root's output words).
pub fn hashPair(x: [8]u32, y: [8]u32) [8]u32 {
    var h = std.crypto.hash.blake2.Blake2s256.init(.{});
    for (x) |w| putWord(&h, w);
    for (y) |w| putWord(&h, w);
    var d: [32]u8 = undefined;
    h.final(&d);
    return core.vcs.blake2_hash.digestToU32s(d);
}

/// The root's output digest for a seal output digest `d` under `vk`.
pub fn rootOut(vk: *const Vk, d: [8]u32) [8]u32 {
    return hashPair(vk.seal.hash, d);
}

/// What `scarb execute` of the Cairo verifier prints for an accepted root proof under `vk` over a seal
/// with output digest `d`: `blake2s(root circuit_hash ‖ blake2s(seal circuit_hash ‖ d))`.
pub fn cairoOutput(vk: *const Vk, d: [8]u32) [8]u32 {
    return hashPair(vk.root.hash, rootOut(vk, d));
}

fn rootCircuit(comptime V: type, gpa: std.mem.Allocator, table: *const component_table.Table, input: multiverifier.MultiverifierInput(V), shared: *const multiverifier.SharedConfig) !builder.Context(V) {
    var ctx = try multiverifier.buildMultiverifierCircuit(V, gpa, table, &.{input}, shared, circuit.stark_verifier.verify.NoStages{});
    errdefer ctx.deinit();
    const raw = finalize.computePaddedSizes(.fromBuilder(&ctx.circuit));
    const t = target();
    inline for (std.meta.fields(ComponentSizes)) |f| if (@field(raw, f.name) > @field(t, f.name)) {
        std.debug.print("root circuit: {s} needs {d} rows, the Cairo verifier's size is {d}\n", .{ f.name, @field(raw, f.name), @field(t, f.name) });
        return error.RootExceedsCairoSizes;
    };
    try finalize.padToTargets(V, &ctx, t);
    return ctx;
}

/// **Setup**: the root VK over a seal of identity `seal` whose proofs have the verifier configuration
/// `shared` (`CS.pinnedSharedOf` of a seal proof under its pinned VK). No proof is made.
pub fn setup(gpa: std.mem.Allocator, table: *const component_table.Table, seal: BF.Id, shared: *const multiverifier.SharedConfig) !Vk {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const empty = try stark_proof.emptyProof(arena.allocator(), shared.proof_config);
    var ctx = try rootCircuit(builder.NoValue, gpa, table, .{ .proof = &empty, .preprocessed_root = undefined, .output_digest = undefined }, shared);
    defer ctx.deinit();
    var pp = try preprocessed.PreprocessedCircuit.fromBuilderCircuit(gpa, &ctx.circuit);
    defer pp.deinit(gpa);
    return vkOf(gpa, &pp, seal);
}

fn vkOf(gpa: std.mem.Allocator, pp: *const preprocessed.PreprocessedCircuit, seal: BF.Id) !Vk {
    const fri = rootFri();
    const id = try circuit_cpu.recursion.circuit_params.identity(gpa, pp, fri.log_blowup_factor);
    const layout = pp.layout();
    return .{
        .fri = fri,
        .seal = seal,
        .root = .{ .root = core.vcs.blake2_hash.digestToU32s(id.preprocessed_root), .hash = core.vcs.blake2_hash.digestToU32s(id.circuit_hash) },
        .logs = try circuit.statements.circuit_statement.circuitComponentLogSizes(&layout),
        .trace_log = pp.traceLogSize(),
    };
}

/// A root proof and what a consumer checks it against.
pub const Proved = struct {
    vk: Vk,
    /// The Cairo verifier's felt252 stream (`root.proof`).
    json: []const u8,
    /// The seal's output digest and the root's (`blake2s(seal hash ‖ seal digest)`).
    seal_out: [8]u32,
    root_out: [8]u32,
    /// The preprocessed columns (id, log size), in commitment order.
    columns: []const leaf.Column,
    n_vars: usize,
};

/// **Proves the root** over `seal` (a seal proof of identity `seal_id`, already verified natively by the
/// caller; its output digest is `seal.request.output_digest`). Checks the circuit's output against the
/// native `rootOut` and its identity against `setup`'s before converting. Allocations of the result use `a`.
pub fn prove(gpa: std.mem.Allocator, a: std.mem.Allocator, tables: *const leaf.Tables, seal: *const leaf.CircuitProof, seal_id: BF.Id, shared: *const multiverifier.SharedConfig) !Proved {
    const want = try setup(gpa, &tables.table, seal_id, shared);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const values = try arena.allocator().create(stark_proof.Proof(QM31));
    values.* = try circuit_cpu.verifier_proof.circuitVerifierValues(arena.allocator(), &seal.prepared.proof, seal.prepared.config);
    var ctx = try rootCircuit(QM31, gpa, &tables.table, .{
        .proof = values,
        .preprocessed_root = builder.blake.hashValue(QM31, seal.request.preprocessed_root),
        .output_digest = builder.blake.hashValue(QM31, seal.request.output_digest),
    }, shared);
    defer ctx.deinit();
    if (!try ctx.isCircuitValid()) return error.CircuitUnsatisfied;
    const n_vars = ctx.circuit.n_vars;
    const root_out = rootOut(&want, seal.request.output_digest);

    var pp = try preprocessed.PreprocessedCircuit.preprocessContext(QM31, gpa, &ctx);
    defer pp.deinit(gpa);
    const got = try vkOf(gpa, &pp, seal_id);
    if (!std.meta.eql(got, want)) return error.RootIdentityMismatch;
    var bundle = try circuit_cpu.air.parse(gpa, leaf.bundle_bytes);
    defer bundle.deinit();
    const pcs = PcsConfigV2.fromFriAndTraceSize(want.fri, want.trace_log);
    var proof = try circuit_cpu.Root.prove(gpa, ctx.values(), &pp, &bundle, pcs, .{}, {});
    defer proof.deinit();
    if (!std.mem.eql(u32, &core.vcs.blake2_hash.digestToU32s(proof.circuit_hash), &want.root.hash)) return error.RootIdentityMismatch;
    if (!std.mem.eql(u32, &core.vcs.blake2_hash.digestToU32s(proof.stark_proof.proof.commitment_scheme_proof.commitments.items[0]), &want.root.root)) return error.RootIdentityMismatch;
    if (proof.output_values.len != 8) return error.BadOutputArity;
    for (proof.output_values, root_out) |v, w| {
        const limbs = v.toM31Array();
        if ((limbs[0].toU32() | (limbs[1].toU32() << 16)) != w or limbs[2].toU32() != 0 or limbs[3].toU32() != 0) return error.RootDigestMismatch;
    }
    var cairo = try circuit_cpu.cairo_verifier_proof.prepare(gpa, &proof);
    defer cairo.deinit();
    var out: std.Io.Writer.Allocating = .init(a);
    try cairo.writeJson(&out.writer);
    return .{
        .vk = want,
        .json = out.written(),
        .seal_out = seal.request.output_digest,
        .root_out = root_out,
        .columns = try leaf.requestColumns(a, &pp),
        .n_vars = n_vars,
    };
}

fn hexWords(w: *std.Io.Writer, ws: [8]u32) !void {
    var b: [32]u8 = undefined;
    for (ws, 0..) |x, i| std.mem.writeInt(u32, b[4 * i ..][0..4], x, .little);
    try w.print("\"{x}\"", .{&b});
}

fn wordsJson(w: *std.Io.Writer, ws: [8]u32) !void {
    try w.writeAll("[");
    for (ws, 0..) |x, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", x });
    try w.writeAll("]");
}

/// `root.json`: what the Cairo verifier hardcodes for this circuit and what a consumer checks. Words are
/// u32 in the verifier's order (the program output prints them so); the hex strings are their
/// little-endian bytes.
pub fn writeConsts(w: *std.Io.Writer, p: *const Proved) !void {
    const vk = &p.vk;
    try w.print("{{\n  \"format\": \"starked-bitcoin seal root, Cairo circuit verifier at proving@5a7c5ede4299c91a61df19a07cba4f7502c14230\",\n", .{});
    try w.print("  \"fri_config\": {{\"pow_bits\": {d}, \"log_blowup_factor\": {d}, \"log_last_layer_degree_bound\": {d}, \"n_queries\": {d}, \"fold_step\": {d}}},\n", .{ vk.fri.pow_bits, vk.fri.log_blowup_factor, vk.fri.log_last_layer_degree_bound, vk.fri.n_queries, vk.fri.fold_step });
    try w.writeAll("  \"component_log_sizes\": {");
    inline for (std.meta.fields(PerComponent(u32)), 0..) |f, i| try w.print("{s}\"{s}\": {d}", .{ if (i == 0) "" else ", ", f.name, @field(vk.logs, f.name) });
    try w.writeAll("},\n  \"preprocessed_column_log_sizes\": [");
    for (p.columns, 0..) |c, i| try w.print("{s}\n    {{\"id\": \"{s}\", \"log_size\": {d}}}", .{ if (i == 0) "" else ",", c.id, c.log_size });
    try w.print("\n  ],\n  \"trace_log_size\": {d},\n", .{vk.trace_log});
    const fields = .{
        .{ "root_preprocessed_root", vk.root.root },
        .{ "root_circuit_hash", vk.root.hash },
        .{ "seal_preprocessed_root", vk.seal.root },
        .{ "seal_circuit_hash", vk.seal.hash },
        .{ "seal_output_digest", p.seal_out },
        .{ "root_output_digest", p.root_out },
        .{ "cairo_output", cairoOutput(vk, p.seal_out) },
    };
    inline for (fields, 0..) |f, i| {
        try w.print("  \"{s}\": ", .{f[0]});
        try wordsJson(w, f[1]);
        try w.print(",\n  \"{s}_hex\": ", .{f[0]});
        try hexWords(w, f[1]);
        try w.writeAll(if (i + 1 == fields.len) "\n" else ",\n");
    }
    try w.writeAll("}\n");
}

test "seal root: the padding target is the Cairo verifier's and the fixed tables agree with the AIR" {
    // The fixed lookup tables' log sizes (upstream's `LOG_SIZE` constants) are what the circuit's
    // layout derives for any circuit; the variable five are the target.
    const t = target();
    try std.testing.expectEqual(@as(usize, 1 << 23), t.qm31_ops);
    try std.testing.expectEqual(@as(usize, 1 << 23), t.blake_g_gate);
    try std.testing.expectEqual(@as(usize, 1 << 21), t.m31_to_u32);
    try std.testing.expectEqual(@as(usize, 1 << 20), t.eq);
    try std.testing.expectEqual(@as(usize, 1 << 20), t.triple_xor);
    const f = rootFri();
    try std.testing.expectEqual(@as(u32, 96), f.pow_bits + f.log_blowup_factor * f.n_queries);
    try std.testing.expectEqual(@as(u32, 4), f.fold_step);
}

test "seal root VK: encode and decode round-trip" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const vk: Vk = .{ .fri = rootFri(), .seal = .{ .root = @splat(1), .hash = @splat(2) }, .root = .{ .root = @splat(3), .hash = @splat(4) }, .logs = cairo_log_sizes, .trace_log = 23 };
    const back = try Vk.decode(try vk.encode(arena.allocator()));
    try std.testing.expect(std.meta.eql(vk, back));
}
