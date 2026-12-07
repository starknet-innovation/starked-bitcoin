//! `chainproof`: the header-chain proof as a file (PROOF-STORE, D-036; docs/design/proof-store.md).
//!
//!   chainproof setup <n_queries> <pow_bits> <max_log> <headers.bin> <out.vk>
//!       The frozen node shape and the VK (leaf identities for segment log sizes 9..max_log).
//! `<vk>` is a VK file, or `mainnet` for the pinned production VK built into the binary.
//!
//!   chainproof prove <vk> <headers.bin> <to> <out.sbchain> [--from <in.sbchain>] [--segments K] [--max-log L]
//!       Proves headers [0, to) (or extends a verified <in.sbchain> to `to`). Checkpoints after
//!       every segment to <out.sbchain>.ckpt and resumes from it. Writes the file, then reloads and
//!       verifies it. `--segments K` stops after K segments (rerun to continue): a driver loop of
//!       one-segment processes bounds memory on long runs (tools/prove_loop.sh).
//!   chainproof verify <vk> <file.sbchain> [--min-work <hex>]
//!       Standalone verification with the VK pinned. The chainwork must reach a trusted minimum (it
//!       is the only defence against a cheap low-difficulty chain): by default Bitcoin Core's
//!       mainnet `nMinimumChainWork`; `--min-work 0` disables the check (e.g. for a short test chain).
//!   chainproof info <file.sbchain>
//!       What a file holds (plan, peaks, provenance), without verifying it.
//!   chainproof compact <vk> <in.sbchain> <out.sbchain> [--min-work <hex> | --min-work 0]
//!       Verifies <in.sbchain>, then writes its verify-only form: the root proof without the peak
//!       proofs (~1/16 of the size for 15 peaks), and verifies it as read back. Every verifier
//!       accepts it and reaches the same tip, work and `T`; `prove --from` cannot extend it (keep
//!       the full file for that).
//!   chainproof inclusion <vk> <file.sbchain> <headers.bin> <height>
//!       Prints and checks the MMR inclusion path of a block hash in the (verified) file's `T`.
//!
//!   chainproof prove-block <block.bin> <undo.bin | -> <headers.bin> <height> <file.sbchain> <out.sbblock> [--test-strength]
//!       Proves one block (BLOCK-DATA): its checks, its block hash and its commitment
//!       `blake2s(undo)` (D-038) as public inputs. `undo.bin` is the
//!       undo stream (`0x01` and the spent-output records, scripts/fetch_undo.py); `-` uses the empty
//!       stream (no spent outputs: only right for a coinbase-only block). The block's header must be
//!       `headers.bin`'s at `height`, whose 11 predecessors give the median time past. The file is
//!       self-contained (D-039): it carries those headers with MMR inclusion paths for the chain
//!       `file.sbchain` proves (its length only is read; it is not verified here).
//!   chainproof verify-block <vk> <file.sbchain> <file.sbblock> [--min-work <hex> | --min-work 0] [--test-strength]
//!       Verifies the chain proof, the block file's headers against its MMR root, the block proof
//!       under the pinned FRI configuration, and its height, context and block hash against those
//!       headers. Needs no header file. Prints the proven statement.
//!   chainproof prepare-epoch <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>]
//!   chainproof prove-epoch <headers.bin> <dir> <to> <file.sbchain> [--prepared] [--test-strength] [--uniform | --tiered]
//!       M3b (D-040): proves blocks 0..to from <dir>/blocks/<h>.bin, <dir>/undo/<h>.undo and .ctx
//!       (scripts/fetch_undo.py --ctx) under the epoch's challenge (derived from the blocks' hashes and
//!       commitments), writing <dir>/proofs/<h>.sbblock and the coin set <dir>/set-<to>.bin.
//!   chainproof verify-epoch <vk> <file.sbchain> <dir> <to> [--min-work <hex> | --min-work 0] [--test-strength] [--jobs <n>]
//!       Verifies every block proof against the chain, recomputes the challenge from their hashes and
//!       commitments, and checks that their partial sums minus the coin set's fractions are zero, the
//!       set strictly sorted: the coin set after block `to`. Prints Core's hash_serialized and total.
//!   chainproof prove-epoch-tree <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>] [--test-strength]
//!       BLOCK-REC: the epoch's block proofs (<dir>/proofs) as a forest of recursion trees, one per
//!       aligned subtree; writes the block VK <dir>/blockvk.bin (setup) and <dir>/forest-<to>.bin.
//!   chainproof verify-epoch-tree <vk> <file.sbchain> <dir> <to> [--from <a> <prev-set.bin>] [--min-work <hex> | --min-work 0] [--unpinned]
//!       Verifies the chain proof, the forest against the block VK (identities, keys, proofs, ranges,
//!       the challenge from the seed over the roots, the block hashes against the chain's T) and the
//!       balance against <dir>/set-<to>.bin. Each block proof binds its previous MTP (D-043 part 3).
//!   chainproof prove-epoch-wide <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>] [--test-strength]
//!       BLOCK-REC with wide nodes and per-level shapes (src/recursion/block_tree.zig): writes the tree VK
//!       <dir>/treevk.bin, each proof to <dir>/tree/<k>-<x>.sbproof (a stopped run resumes from them)
//!       and the forest <dir>/forestk-<to>.bin.
//!   chainproof verify-epoch-wide <vk> <file.sbchain> <dir> <to> [--from <a> <prev-set.bin>] [--min-work <hex> | --min-work 0] [--unpinned]
//!       As verify-epoch-tree, for prove-epoch-wide's forest.
//!   chainproof prove-epoch-root <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>] [--set-digests <prev|-> <fin>]
//!       The epoch root over prove-epoch-wide's forest (src/recursion/epoch_root.zig): one proof for the
//!       epoch; writes <dir>/rootvk.bin and <dir>/epochroot-<to>.bin (CPU: small epochs).
//!   chainproof verify-epoch-root <vk> <file.sbchain> <dir> <to> [--from <a> <prev-set.bin>] [--min-work <hex> | --min-work 0] [--unpinned]
//!       Verifies the chain proof, the epoch root proof and the balance against <dir>/set-<to>.bin.
//!   chainproof rebind-block <in.sbblock> <headers.bin> <file.sbchain> <out.sbblock>
//!       Rebuilds a block file's header window for another (longer) chain proof, without re-proving.
//!   chainproof rebind-forest <vk> <in forestk-<to>.bin> <headers.bin> <file.sbchain> <out>
//!       The same for a forest's root paths (an epoch proved under an older chain file).
//!   chainproof setup-vks <out-dir> [--max-m M] [--test-strength] <dir>:<to>[:<from>:<prev-set.bin>]...
//!   chainproof setup-seal-vk <out-dir> <chain-<to>.bin> <joinvk> <pass-dir> [--paths D <header-vk>]
//!   chainproof prove-seal-root <sealvk> <seal-<to>.bin> <out-dir> [--unpinned]
//!   chainproof setup-seal-root <sealvk> <seal-<to>.bin> <out-dir> [--unpinned]
//!       SEAL-ROOT (issue #2): the seal wrapped in one proof the Cairo circuit verifier reads
//!       (`root.proof`, `root.json`, `rootvk.bin`); `setup-seal-root` remakes the root VK only.
//!       Remakes the epoch layers' VKs (tree, root, join) from the forests and one block proof per
//!       size key, proving nothing, and says which equal the pinned ones (vk/epoch/).
//!
//! The epoch verifiers (verify-epoch-tree, -wide, -root, verify-chain) accept only the pinned VKs in
//! vk/epoch/, built into this binary: a VK read from the prover's files could name any circuit.
//! `--unpinned` accepts any VK, for tests (small epochs, test strength); the output says so.
//!
//! `headers.bin`: raw 80-byte headers from height 0. CPU only. `--test-strength`: 3 queries, 10
//! PoW bits (fast, not secure); without it block proofs use the chain proof's 70 queries, 26 bits.

const std = @import("std");
const sb = @import("starked_bitcoin");
const build_options = @import("build_options");
const FriConfigV2 = @import("stwo_core").pcs.config_v2.FriConfigV2;

const S = sb.recursion.store;
const L = sb.recursion.leaf;
const HT = sb.header_tree;
const H = sb.header_chain;

fn usage() noreturn {
    std.debug.print(
        \\usage:
        \\  chainproof setup <n_queries> <pow_bits> <max_log> <headers.bin> <out.vk>
        \\  chainproof prove <vk> <headers.bin> <to> <out.sbchain> [--from <in.sbchain>] [--segments K] [--max-log L]
        \\  chainproof verify <vk> <file.sbchain> [--min-work <hex> | --min-work 0]
        \\  chainproof inclusion <vk> <file.sbchain> <headers.bin> <height>
        \\  chainproof info <file.sbchain>
        \\  chainproof compact <vk> <in.sbchain> <out.sbchain> [--min-work <hex> | --min-work 0]
        \\  chainproof prove-block <block.bin> <undo.bin | -> <headers.bin> <height> <file.sbchain> <out.sbblock> [--test-strength]
        \\  chainproof verify-block <vk> <file.sbchain> <file.sbblock> [--min-work <hex> | --min-work 0] [--test-strength]
        \\  chainproof rebind-block <in.sbblock> <headers.bin> <file.sbchain> <out.sbblock>
        \\  chainproof rebind-forest <vk> <in forestk-<to>.bin> <headers.bin> <file.sbchain> <out>
        \\  chainproof set-pass-model <set.bin> [--per N]
        \\  chainproof setup-vks <out-dir> [--max-m M] [--test-strength] <dir>:<to>[:<from>:<prev-set.bin>]...
        \\  chainproof setup-seal-vk <out-dir> <chain-<to>.bin> <joinvk> <pass-dir> [--paths D <header-vk>]
        \\  chainproof prove-seal-root <sealvk> <seal-<to>.bin> <out-dir> [--unpinned]
        \\  chainproof setup-seal-root <sealvk> <seal-<to>.bin> <out-dir> [--unpinned]
        \\  chainproof prepare-epoch <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>]
        \\  chainproof prove-epoch <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin> | --prepared] [--test-strength]
        \\  chainproof prove-chain <vk> <file.sbchain> <out-dir> [--max-m M] <dir>:<to>[:<from>:<prev-set.bin>][#<prev-hex|->,<fin-hex>]...
        \\  chainproof verify-chain <vk> <file.sbchain> <out-dir> [--min-work <hex> | --min-work 0] [--unpinned] [--set-proofs [--members <f.sbmember>... [--witness-script <hex>]]] <dir>:<to>[:<from>:<prev-set.bin>]...
        \\  chainproof prove-seal <vk> <file.sbchain> <out-dir> [--unpinned] <dir>:<to>[:<from>:<prev-set.bin>]...
        \\  chainproof verify-snapshot <utxo.dat> <headers.bin> <vk> <file.sbchain> <out-dir> [--min-work <hex> | --min-work 0] [--unpinned] <dir>:<to>[:<from>:<prev-set.bin>]...
        \\  chainproof set-to-snapshot <set.bin> <headers.bin> <height> <out.dat> [--network <hex>]
        \\  chainproof verify-seal <vk> <file.sbchain> <out-dir> [--min-work <hex> | --min-work 0] [--unpinned] <dir>:<to>[:<from>:<prev-set.bin>]...
        \\  chainproof prove-set <set.bin> <dir>:<to>[:<from>:<prev-set.bin>] <work-dir> [--test-strength] [--logs l0,...,l11]
        \\  chainproof set-challenge <dir>:<to>[:<from>:<prev-set.bin>] <out.bin>
        \\  chainproof verify-set <work-dir> <dir>:<to>[:<from>:<prev-set.bin>] [--unpinned]
        \\  chainproof set-cut <set.bin> [--logs l0,...,l11]
        \\  chainproof set-member <set.bin> <work-dir> <out.sbmember> <txid>:<vout>...
        \\  chainproof serve-member <set.bin> <work-dir> <port> [--bind <ip>]
        \\  chainproof set-index <set.bin> <work-dir> <out.segindex>
        \\  chainproof verify-member <work-dir> <dir>:<to>[:<from>:<prev-set.bin>] <file.sbmember>... [--unpinned] [--witness-script <hex>]
        \\  chainproof verify-epoch <vk> <file.sbchain> <dir> <to> [--from <a> <prev-set.bin>] [--min-work <hex> | --min-work 0] [--test-strength] [--jobs <n>]
        \\  chainproof prove-epoch-wide|prove-epoch-tree <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>] [--test-strength]
        \\  chainproof prove-epoch-root <headers.bin> <dir> <to> <file.sbchain> [--from <a> <prev-set.bin>] [--set-digests <prev|-> <fin>]
        \\  chainproof verify-epoch-wide|verify-epoch-tree|verify-epoch-root <vk> <file.sbchain> <dir> <to> [--from <a> <prev-set.bin>] [--min-work <hex> | --min-work 0] [--unpinned]
        \\
    , .{});
    std.process.exit(2);
}

pub fn main() !void {
    // Debug builds check for leaks; release builds use libc malloc, which returns freed memory
    // (DebugAllocator's growth made a full-chain run swap, 2026-10-10).
    var gpa_state: std.heap.DebugAllocator(.{}) = .init;
    defer if (@import("builtin").mode == .Debug) {
        _ = gpa_state.deinit();
    };
    const gpa = if (@import("builtin").mode == .Debug) gpa_state.allocator() else std.heap.c_allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const args = try std.process.argsAlloc(a);
    if (args.len < 2) usage();
    const cmd = args[1];
    if (std.mem.eql(u8, cmd, "setup") and args.len == 7) return setup(gpa, a, try parseU32(args[2]), try parseU32(args[3]), try parseU32(args[4]), args[5], args[6]);
    if (std.mem.eql(u8, cmd, "prove") and args.len >= 6) {
        var from: ?[]const u8 = null;
        var max_segments: ?usize = null;
        var max_log: ?u32 = null;
        var i: usize = 6;
        while (i + 1 < args.len) : (i += 2) {
            if (std.mem.eql(u8, args[i], "--from")) from = args[i + 1] else if (std.mem.eql(u8, args[i], "--segments")) max_segments = try std.fmt.parseInt(usize, args[i + 1], 10) else if (std.mem.eql(u8, args[i], "--max-log")) max_log = try std.fmt.parseInt(u32, args[i + 1], 10) else usage();
        }
        if (i != args.len) usage();
        return prove(gpa, a, args[2], args[3], try std.fmt.parseInt(usize, args[4], 10), args[5], from, max_segments, max_log);
    }
    if (std.mem.eql(u8, cmd, "verify") and (args.len == 4 or (args.len == 6 and std.mem.eql(u8, args[4], "--min-work"))))
        return verify(gpa, a, args[2], args[3], if (args.len == 6) try std.fmt.parseInt(u256, args[5], 16) else core_min_work);
    if (std.mem.eql(u8, cmd, "info") and args.len == 3) return info(gpa, a, args[2]);
    if (std.mem.eql(u8, cmd, "compact") and (args.len == 5 or (args.len == 7 and std.mem.eql(u8, args[5], "--min-work"))))
        return compact(gpa, a, args[2], args[3], args[4], if (args.len == 7) try std.fmt.parseInt(u256, args[6], 16) else core_min_work);
    if (std.mem.eql(u8, cmd, "prove-block") and (args.len == 8 or (args.len == 9 and std.mem.eql(u8, args[8], "--test-strength"))))
        return proveBlock(gpa, a, args[2], args[3], args[4], try std.fmt.parseInt(u32, args[5], 10), args[6], args[7], args.len == 9);
    if (std.mem.eql(u8, cmd, "verify-block") and args.len >= 5) {
        var min_work: u256 = core_min_work;
        var weak = false;
        var i: usize = 5;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--test-strength")) {
                weak = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--min-work") and i + 1 < args.len) {
                min_work = try std.fmt.parseInt(u256, args[i + 1], 16);
                i += 2;
            } else usage();
        }
        return verifyBlock(gpa, a, args[2], args[3], args[4], min_work, weak);
    }
    const prepare_epoch = std.mem.eql(u8, cmd, "prepare-epoch");
    if ((prepare_epoch or std.mem.eql(u8, cmd, "prove-epoch")) and args.len >= 6) {
        var weak = false;
        var prepared = false;
        var from: EpochFrom = .{};
        var i: usize = 6;
        while (i < args.len) {
            if (prepare_epoch and !std.mem.eql(u8, args[i], "--from")) usage();
            if (std.mem.eql(u8, args[i], "--prepared")) {
                prepared = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--test-strength")) {
                weak = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--tiered")) {
                from.size = .tiered;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--tight")) {
                from.size = .tight;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--early")) {
                from.size = .early;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--uniform")) {
                from.size = .uniform;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--from") and i + 2 < args.len) {
                from.height = try std.fmt.parseInt(u32, args[i + 1], 10);
                from.prev_set = args[i + 2];
                i += 3;
            } else usage();
        }
        if (prepared and from.prev_set != null) usage();
        return proveEpoch(gpa, a, args[2], args[3], try std.fmt.parseInt(u32, args[4], 10), args[5], weak, from, if (prepare_epoch) .prepare else if (prepared) .prepared else .legacy);
    }
    if (std.mem.eql(u8, cmd, "verify-epoch") and args.len >= 6) {
        var min_work: u256 = core_min_work;
        var weak = false;
        var from: EpochFrom = .{};
        var i: usize = 6;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--test-strength")) {
                weak = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--min-work") and i + 1 < args.len) {
                min_work = try std.fmt.parseInt(u256, args[i + 1], 16);
                i += 2;
            } else if (std.mem.eql(u8, args[i], "--from") and i + 2 < args.len) {
                from = .{ .height = try std.fmt.parseInt(u32, args[i + 1], 10), .prev_set = args[i + 2], .jobs = from.jobs };
                i += 3;
            } else if (std.mem.eql(u8, args[i], "--jobs") and i + 1 < args.len) {
                from.jobs = try std.fmt.parseInt(u32, args[i + 1], 10);
                if (from.jobs == 0) usage();
                i += 2;
            } else usage();
        }
        return verifyEpoch(gpa, a, args[2], args[3], args[4], try std.fmt.parseInt(u32, args[5], 10), min_work, weak, from);
    }
    if ((std.mem.eql(u8, cmd, "prove-epoch-tree") or std.mem.eql(u8, cmd, "verify-epoch-tree") or
        std.mem.eql(u8, cmd, "prove-epoch-wide") or std.mem.eql(u8, cmd, "verify-epoch-wide") or
        std.mem.eql(u8, cmd, "prove-epoch-root") or std.mem.eql(u8, cmd, "verify-epoch-root")) and args.len >= 6)
    {
        var min_work: u256 = core_min_work;
        var from: EpochFrom = .{};
        var i: usize = 6;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--min-work") and i + 1 < args.len) {
                min_work = try std.fmt.parseInt(u256, args[i + 1], 16);
                i += 2;
            } else if (std.mem.eql(u8, args[i], "--test-strength")) {
                from.weak = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--unpinned") and std.mem.startsWith(u8, cmd, "verify-")) {
                from.unpinned = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--from") and i + 2 < args.len) {
                from.height = try std.fmt.parseInt(u32, args[i + 1], 10);
                from.prev_set = args[i + 2];
                i += 3;
            } else if (std.mem.eql(u8, args[i], "--set-digests") and i + 2 < args.len) {
                from.digests = .{ .prev = if (std.mem.eql(u8, args[i + 1], "-")) null else try parseDigest(args[i + 1]), .fin = try parseDigest(args[i + 2]) };
                i += 3;
            } else usage();
        }
        if (std.mem.eql(u8, cmd, "prove-epoch-tree"))
            return proveEpochTree(gpa, a, args[2], args[3], try std.fmt.parseInt(u32, args[4], 10), args[5], from);
        if (std.mem.eql(u8, cmd, "prove-epoch-wide"))
            return proveEpochWide(gpa, a, args[2], args[3], try std.fmt.parseInt(u32, args[4], 10), args[5], from);
        if (std.mem.eql(u8, cmd, "prove-epoch-root"))
            return proveEpochRoot(gpa, a, args[2], args[3], try std.fmt.parseInt(u32, args[4], 10), args[5], from);
        if (std.mem.eql(u8, cmd, "verify-epoch-root"))
            return verifyEpochRoot(gpa, a, args[2], args[3], args[4], try std.fmt.parseInt(u32, args[5], 10), min_work, from);
        if (std.mem.eql(u8, cmd, "verify-epoch-wide"))
            return verifyEpochWide(gpa, a, args[2], args[3], args[4], try std.fmt.parseInt(u32, args[5], 10), min_work, from);
        return verifyEpochTree(gpa, a, args[2], args[3], args[4], try std.fmt.parseInt(u32, args[5], 10), min_work, from);
    }
    if (std.mem.eql(u8, cmd, "prove-chain") and args.len >= 7) {
        var max_m: ?usize = null;
        var specs: std.ArrayList(ChainSpec) = .empty;
        var i: usize = 5;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--max-m") and i + 1 < args.len) {
                max_m = try std.fmt.parseInt(usize, args[i + 1], 10);
                i += 2;
            } else {
                try specs.append(a, parseChainSpec(args[i]) catch usage());
                i += 1;
            }
        }
        return proveChain(gpa, a, args[2], args[3], args[4], max_m, specs.items);
    }
    if (std.mem.eql(u8, cmd, "verify-chain") and args.len >= 7) {
        var min_work: u256 = core_min_work;
        var unpinned = false;
        var set_proofs = false;
        var specs: std.ArrayList(ChainSpec) = .empty;
        var members: std.ArrayList([]const u8) = .empty;
        var script: ?[]const u8 = null;
        var i: usize = 5;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--members")) {
                i += 1;
                while (i < args.len and std.mem.endsWith(u8, args[i], ".sbmember")) : (i += 1) try members.append(a, args[i]);
                if (members.items.len == 0) usage();
                continue;
            }
            if (std.mem.eql(u8, args[i], "--witness-script") and i + 1 < args.len) {
                const hex = args[i + 1];
                if (hex.len % 2 != 0 or hex.len == 0) usage();
                script = try std.fmt.hexToBytes(try a.alloc(u8, hex.len / 2), hex);
                i += 2;
                continue;
            }
            if (std.mem.eql(u8, args[i], "--min-work") and i + 1 < args.len) {
                min_work = try std.fmt.parseInt(u256, args[i + 1], 16);
                i += 2;
            } else if (std.mem.eql(u8, args[i], "--unpinned")) {
                unpinned = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--set-proofs")) {
                set_proofs = true;
                i += 1;
            } else {
                try specs.append(a, parseChainSpec(args[i]) catch usage());
                i += 1;
            }
        }
        if (specs.items.len < 2) usage();
        if ((members.items.len != 0 or script != null) and !set_proofs) usage();
        if (script != null and members.items.len == 0) usage();
        if (set_proofs) return verifyChainSetProofs(gpa, a, args[2], args[3], args[4], min_work, unpinned, specs.items, members.items, script);
        return verifyChainCmd(gpa, a, args[2], args[3], args[4], min_work, unpinned, set_proofs, specs.items);
    }
    if ((std.mem.eql(u8, cmd, "prove-seal") or std.mem.eql(u8, cmd, "verify-seal")) and args.len >= 7) {
        var min_work: u256 = core_min_work;
        var unpinned = false;
        var paths: ?usize = null;
        var specs: std.ArrayList(ChainSpec) = .empty;
        var i: usize = 5;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--min-work") and i + 1 < args.len) {
                min_work = try std.fmt.parseInt(u256, args[i + 1], 16);
                i += 2;
            } else if (std.mem.eql(u8, args[i], "--unpinned")) {
                unpinned = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--check")) {
                CS.check_only = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--paths") and i + 1 < args.len) {
                paths = try std.fmt.parseInt(usize, args[i + 1], 10);
                i += 2;
            } else {
                try specs.append(a, parseChainSpec(args[i]) catch usage());
                i += 1;
            }
        }
        if (specs.items.len < 2) usage();
        if (std.mem.eql(u8, cmd, "prove-seal")) return proveSeal(gpa, a, args[2], args[3], args[4], unpinned, paths, specs.items);
        _ = try verifySeal(gpa, a, args[2], args[3], args[4], min_work, unpinned, paths, specs.items);
        return;
    }
    if (std.mem.eql(u8, cmd, "set-to-snapshot") and (args.len == 6 or (args.len == 8 and std.mem.eql(u8, args[6], "--network")))) {
        var net = SNAP.mainnet_magic;
        if (args.len == 8) _ = std.fmt.hexToBytes(&net, args[7]) catch usage();
        return setToSnapshot(gpa, a, args[2], args[3], std.fmt.parseInt(u32, args[4], 10) catch usage(), args[5], net);
    }
    if (std.mem.eql(u8, cmd, "verify-snapshot") and args.len >= 9) {
        var min_work: u256 = core_min_work;
        var unpinned = false;
        var specs: std.ArrayList(ChainSpec) = .empty;
        var i: usize = 7;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--min-work") and i + 1 < args.len) {
                min_work = try std.fmt.parseInt(u256, args[i + 1], 16);
                i += 2;
            } else if (std.mem.eql(u8, args[i], "--unpinned")) {
                unpinned = true;
                i += 1;
            } else {
                try specs.append(a, parseChainSpec(args[i]) catch usage());
                i += 1;
            }
        }
        if (specs.items.len < 2) usage();
        return verifySnapshot(gpa, a, args[2], args[3], args[4], args[5], args[6], min_work, unpinned, specs.items);
    }
    if ((std.mem.eql(u8, cmd, "prove-seal-root") or std.mem.eql(u8, cmd, "setup-seal-root")) and (args.len == 5 or (args.len == 6 and std.mem.eql(u8, args[5], "--unpinned"))))
        return sealRoot(gpa, a, args[2], args[3], args[4], args.len == 6, std.mem.eql(u8, cmd, "prove-seal-root"));
    if (std.mem.eql(u8, cmd, "setup-seal-vk") and args.len == 6) return setupSealVk(gpa, a, args[2], args[3], args[4], args[5], null);
    if (std.mem.eql(u8, cmd, "setup-seal-vk") and args.len == 9 and std.mem.eql(u8, args[6], "--paths")) {
        const d = std.fmt.parseInt(usize, args[7], 10) catch usage();
        return setupSealVk(gpa, a, args[2], args[3], args[4], args[5], .{ .d = d, .vk = args[8] });
    }
    if (std.mem.eql(u8, cmd, "prove-set") and args.len >= 5) {
        var weak = false;
        var logs: ?ST.Logs = null;
        var i: usize = 5;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--test-strength")) {
                weak = true;
                i += 1;
            } else if (std.mem.eql(u8, args[i], "--logs") and i + 1 < args.len) {
                var ls: ST.Logs = undefined;
                var it = std.mem.splitScalar(u8, args[i + 1], ',');
                for (&ls) |*l| l.* = try parseU32(it.next() orelse usage());
                if (it.next() != null) usage();
                logs = ls;
                i += 2;
            } else usage();
        }
        return proveSet(gpa, a, args[2], parseChainSpec(args[3]) catch usage(), args[4], weak, logs orelse default_set_logs);
    }
    if (std.mem.eql(u8, cmd, "set-challenge") and args.len == 4) {
        const ch = try epochChallenge(gpa, a, parseChainSpec(args[2]) catch usage());
        try S.writeFileAtomic(args[3], try ST.encodeChallenge(a, ch));
        std.debug.print("set challenge of {s} written to {s}\n", .{ args[2], args[3] });
        return;
    }
    if (std.mem.eql(u8, cmd, "set-cut") and (args.len == 3 or (args.len == 5 and std.mem.eql(u8, args[3], "--logs")))) {
        var logs = default_set_logs;
        if (args.len == 5) {
            var it = std.mem.splitScalar(u8, args[4], ',');
            for (&logs) |*l| l.* = try parseU32(it.next() orelse usage());
        }
        return setCut(gpa, args[2], logs);
    }
    if (std.mem.eql(u8, cmd, "set-member") and args.len >= 6)
        return setMember(gpa, a, args[2], args[3], args[4], args[5..]);
    if (std.mem.eql(u8, cmd, "set-index") and args.len == 5)
        return setIndex(gpa, a, args[2], args[3], args[4]);
    if (std.mem.eql(u8, cmd, "serve-member") and (args.len == 5 or (args.len == 7 and std.mem.eql(u8, args[5], "--bind"))))
        return serveMember(gpa, a, args[2], args[3], try std.fmt.parseInt(u16, args[4], 10), if (args.len == 7) args[6] else "127.0.0.1");
    if (std.mem.eql(u8, cmd, "verify-member") and args.len >= 5) {
        var files: std.ArrayList([]const u8) = .empty;
        var unpinned = false;
        var script: ?[]const u8 = null;
        var i: usize = 4;
        while (i < args.len) : (i += 1) {
            if (std.mem.eql(u8, args[i], "--unpinned")) unpinned = true else if (std.mem.eql(u8, args[i], "--witness-script") and i + 1 < args.len) {
                i += 1;
                const hex = args[i];
                if (hex.len % 2 != 0 or hex.len == 0) usage();
                script = try std.fmt.hexToBytes(try a.alloc(u8, hex.len / 2), hex);
            } else if (std.mem.startsWith(u8, args[i], "--")) usage() else try files.append(a, args[i]);
        }
        if (files.items.len == 0) usage();
        return verifyMemberCmd(gpa, a, args[2], parseChainSpec(args[3]) catch usage(), files.items, unpinned, script);
    }
    if (std.mem.eql(u8, cmd, "verify-set") and (args.len == 4 or (args.len == 5 and std.mem.eql(u8, args[4], "--unpinned"))))
        return verifySet(gpa, a, args[2], parseChainSpec(args[3]) catch usage(), args.len == 5);
    if (std.mem.eql(u8, cmd, "set-pass-model") and (args.len == 3 or (args.len == 5 and std.mem.eql(u8, args[3], "--per"))))
        return setPassModel(gpa, args[2], if (args.len == 5) try std.fmt.parseInt(u32, args[4], 10) else 23000);
    if (std.mem.eql(u8, cmd, "setup-vks") and args.len >= 4) {
        var max_m: ?usize = null;
        var weak = false;
        var specs: std.ArrayList(ChainSpec) = .empty;
        var i: usize = 3;
        while (i < args.len) {
            if (std.mem.eql(u8, args[i], "--max-m") and i + 1 < args.len) {
                max_m = try std.fmt.parseInt(usize, args[i + 1], 10);
                i += 2;
            } else if (std.mem.eql(u8, args[i], "--test-strength")) {
                weak = true;
                i += 1;
            } else {
                try specs.append(a, parseChainSpec(args[i]) catch usage());
                i += 1;
            }
        }
        if (specs.items.len == 0) usage();
        return setupVks(gpa, a, args[2], max_m, weak, specs.items);
    }
    if (std.mem.eql(u8, cmd, "join-demo") and args.len == 8)
        return joinDemo(gpa, a, args[2], try std.fmt.parseInt(u32, args[3], 10), args[4], try std.fmt.parseInt(u32, args[5], 10), try std.fmt.parseInt(u32, args[6], 10), args[7]);
    if (std.mem.eql(u8, cmd, "rebind-block") and args.len == 6) return rebindBlock(gpa, a, args[2], args[3], args[4], args[5]);
    if (std.mem.eql(u8, cmd, "rebind-forest") and args.len == 7) return rebindForest(gpa, a, args[2], args[3], args[4], args[5], args[6]);
    if (std.mem.eql(u8, cmd, "inclusion") and args.len == 6) return inclusion(gpa, a, args[2], args[3], args[4], try std.fmt.parseInt(usize, args[5], 10));
    usage();
}

fn parseU32(s: []const u8) !u32 {
    return std.fmt.parseInt(u32, s, 10);
}

fn secs(t: u64) f64 {
    return @as(f64, @floatFromInt(t)) / 1e9;
}

fn loadHeaderFile(a: std.mem.Allocator, path: []const u8) ![]const H.Header {
    const raw = try S.readFile(a, path);
    if (raw.len % 80 != 0) return error.BadHeaderFile;
    const out = try a.alloc(H.Header, raw.len / 80);
    @memcpy(std.mem.sliceAsBytes(out), raw);
    return out;
}

fn printWords(label: []const u8, w: [8]u32) void {
    std.debug.print("{s}", .{label});
    for (w) |x| std.debug.print("{x:0>8}", .{x});
    std.debug.print("\n", .{});
}

/// Block hash in display order (big-endian hex, as explorers show it).
fn printHash(label: []const u8, w: [8]u32) void {
    var bytes: [32]u8 = undefined;
    for (w, 0..) |x, i| std.mem.writeInt(u32, bytes[4 * i ..][0..4], x, .big);
    std.mem.reverse(u8, &bytes);
    std.debug.print("{s}{x}\n", .{ label, bytes });
}

fn setup(gpa: std.mem.Allocator, a: std.mem.Allocator, n_queries: u32, pow_bits: u32, max_log: u32, headers_path: []const u8, out: []const u8) !void {
    const all = try loadHeaderFile(a, headers_path);
    const fri = try FriConfigV2.init(pow_bits, 0, 1, n_queries, 1);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var timer = try std.time.Timer.start();
    var su = try S.setup(gpa, a, tables, fri, max_log, all);
    defer su.shape.deinit(gpa);
    try S.writeFileAtomic(out, try su.vk.encode(a));
    std.debug.print("setup: queries {d}, pow {d}, segment logs 9..{d}; {d:.1}s\n", .{ n_queries, pow_bits, max_log, secs(timer.read()) });
    printWords("  vk digest  ", try su.vk.digest(a));
    printWords("  node root  ", su.vk.node.root);
    printWords("  node hash  ", su.vk.node.hash);
    std.debug.print("  wrote {s}\n", .{out});
}

/// Bitcoin Core's mainnet `nMinimumChainWork` (kernel/chainparams.cpp at c067aa716f8c, 2026-10-09;
/// the work at about height 966143): the default minimum `verify` requires, as Core refuses to sync
/// a lower-work chain. Checked by `tools/specfuzz/check_constants.py`.
const core_min_work: u256 = 0x145ec036acc5ba740052af1a0;

/// The pinned production VK (`vk/mainnet-q70-p26-l20.vk`): 70 queries, 26 PoW bits, segment log
/// sizes 9..20. `mainnet` as the VK argument selects it.
const mainnet_vk = @embedFile("vk:mainnet");

fn loadVk(a: std.mem.Allocator, path: []const u8) !S.Vk {
    const vk = try S.Vk.decode(a, if (std.mem.eql(u8, path, "mainnet")) mainnet_vk else try S.readFile(a, path));
    var d: [8]u32 = try vk.digest(a);
    std.debug.print("VK {s}: digest ", .{path});
    for (&d) |w| std.debug.print("{x:0>8}", .{w});
    std.debug.print(" (queries {d}, pow {d}, segment logs 9..{d})\n", .{ vk.fri.n_queries, vk.fri.pow_bits, vk.max_log });
    return vk;
}

/// The epoch layers' pinned production VKs (`vk/epoch/`), by kind. A VK names the circuits a proof
/// must be from; one read from the prover's files could name a circuit that checks nothing, so the
/// epoch verifiers accept only these (or any, with `--unpinned`, for tests). Each is remade from
/// public inputs (the forest, one block proof per size key, the circuit programs in this binary) by
/// `chainproof setup-vks`, byte for byte.
const PinnedVk = struct { name: []const u8, bytes: []const u8 };
const VkKind = enum { block, tree, root, join, set, seal, sealroot };
const pinned_vks = struct {
    const block = [_]PinnedVk{};
    const tree = [_]PinnedVk{
        .{ .name = "vk/epoch/tree-935001-945000.vk", .bytes = @embedFile("vk:epoch/tree-935001-945000") },
        .{ .name = "vk/epoch/tree-945001-972500.vk", .bytes = @embedFile("vk:epoch/tree-945001-972500") },
    };
    // Both mainnet epochs' standalone roots (16 children, a previous set, one node shape).
    const root = [_]PinnedVk{
        .{ .name = "vk/epoch/root-16-prev.vk", .bytes = @embedFile("vk:epoch/root-16-prev") },
    };
    const join = [_]PinnedVk{
        .{ .name = "vk/epoch/join-935001-972500.vk", .bytes = @embedFile("vk:epoch/join-935001-972500") },
    };
    // The coin-set pass at the segment logs every real pass used (max component log 22, leaf trace
    // log 23: the "halved" logs that fit an H200). The three passes of 2026-10-29/30 (sets after
    // 935,000, 945,000 and 972,500) all wrote this VK byte for byte (docs/design/set-pass.md § Step 6).
    const set = [_]PinnedVk{
        .{ .name = "vk/epoch/set-l22.vk", .bytes = @embedFile("vk:epoch/set-l22") },
    };
    // The chain seal (docs/design/chain-seal.md) over the mainnet chain 935,001–972,500 (two epochs of
    // 16 children, from a previous set) and its four set passes: the VK `prove-seal` wrote on 2026-11-04
    // (sha256 `d7340b8a7f0dd954…`), its identity over the pinned join's and set tree's shapes; and the
    // SEAL-T seal (D-052: the header root and block-hash paths in-circuit, `--paths 32`) of 2026-11-06
    // (sha256 `11b274a112525942…`), remade byte for byte by `setup-seal-vk --paths 32`.
    const seal = [_]PinnedVk{
        .{ .name = "vk/epoch/seal-935001-972500.vk", .bytes = @embedFile("vk:epoch/seal-935001-972500") },
        .{ .name = "vk/epoch/sealt-935001-972500.vk", .bytes = @embedFile("vk:epoch/sealt-935001-972500") },
    };
    // SEAL-ROOT (issue #2): the root over the SEAL-T seal above, for upstream's Cairo circuit verifier
    // (proving@5a7c5ed): `prove-seal-root` wrote it on 2026-12-01 (sha256 `1fac46353830c5b1…`, root
    // circuit hash `6d9f1653…`), `setup-seal-root` remakes it byte for byte.
    const sealroot = [_]PinnedVk{
        .{ .name = "vk/epoch/sealroot-935001-972500.vk", .bytes = @embedFile("vk:epoch/sealroot-935001-972500") },
    };
};

fn pinnedOf(kind: VkKind) []const PinnedVk {
    return switch (kind) {
        .block => &pinned_vks.block,
        .tree => &pinned_vks.tree,
        .root => &pinned_vks.root,
        .join => &pinned_vks.join,
        .set => &pinned_vks.set,
        .seal => &pinned_vks.seal,
        .sealroot => &pinned_vks.sealroot,
    };
}

/// The pinned VK equal to `bytes`, if any.
fn pinnedName(kind: VkKind, bytes: []const u8) ?[]const u8 {
    for (pinnedOf(kind)) |p| if (std.mem.eql(u8, p.bytes, bytes)) return p.name;
    return null;
}

/// Reads the `kind` VK at `path` and accepts it only when it is a pinned one (`unpinned`: any, said so).
fn readPinnedVk(a: std.mem.Allocator, kind: VkKind, path: []const u8, unpinned: bool) ![]const u8 {
    const bytes = try S.readFile(a, path);
    if (pinnedName(kind, bytes)) |name| {
        std.debug.print("{s} VK {s}: pinned ({s})\n", .{ @tagName(kind), path, name });
        return bytes;
    }
    if (unpinned) {
        std.debug.print("{s} VK {s}: NOT PINNED, accepted by --unpinned (tests only: it does not fix the circuits)\n", .{ @tagName(kind), path });
        return bytes;
    }
    std.debug.print("REJECTED: {s} VK {s} is not a pinned production VK (vk/epoch/; --unpinned for tests)\n", .{ @tagName(kind), path });
    return error.VkNotPinned;
}

fn fileExists(path: []const u8) bool {
    std.fs.cwd().access(path, .{}) catch return false;
    return true;
}

fn prove(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, headers_path: []const u8, to_req: usize, out: []const u8, from: ?[]const u8, max_segments: ?usize, max_log_req: ?u32) !void {
    const vk = try loadVk(a, vk_path);
    const all = try loadHeaderFile(a, headers_path);
    const to = @min(to_req, all.len);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var timer = try std.time.Timer.start();
    var shape = try S.shapeFromVk(gpa, a, tables, &vk);
    defer shape.deinit(gpa);
    std.debug.print("shape from VK checked: {d:.1}s\n", .{secs(timer.lap())});

    var pr = try S.Prover.init(gpa, a, tables, &shape, &vk);
    defer pr.deinit();
    pr.verbose = true;
    const ckpt = try std.fmt.allocPrint(a, "{s}.ckpt", .{out});
    // Start from the checkpoint if any, else from the input file if any. Stored peaks are
    // verified before anything is built on them.
    const start: ?[]const u8 = if (fileExists(ckpt)) ckpt else from;
    if (start) |path| {
        var c = try S.Chain.decode(gpa, a, try S.readFile(a, path));
        defer c.deinit();
        if (c.root_kind == .none) try S.checkPeaks(gpa, a, tables, &vk, &c) else _ = try S.verifyChain(gpa, a, tables, &vk, &c);
        try pr.continueFrom(&c, all);
        std.debug.print("continuing from {s}: {d} headers, {d} peaks verified ({d:.1}s)\n", .{ path, pr.next, pr.stack.items.len, secs(timer.lap()) });
    }
    if (pr.next > to) return error.AlreadyBeyondTarget;

    // Smaller segments lower the peak memory of a leaf (a 2^20-row leaf peaks near 34 GB); any
    // log size up to the VK's is valid, and the plan stays aligned.
    const max_log = max_log_req orelse vk.max_log;
    if (max_log < HT.MIN_SEG_LOG or max_log > vk.max_log) return error.BadMaxLog;
    const plan = try HT.planSegments(a, pr.next, to, max_log);
    std.debug.print("proving {d} segments, headers {d}..{d}\n", .{ plan.len, pr.next, if (plan.len > 0) plan[plan.len - 1][0] + HT.segHeaders(@intCast(plan[plan.len - 1][1])) - 1 else pr.next });
    for (plan, 0..) |s, i| {
        if (max_segments) |m| if (i == m) {
            // Bounded run: the checkpoint holds the progress; rerun the same command to continue.
            std.debug.print("STOPPED after {d} segments at {d} headers ({d} to go); checkpoint {s}\n", .{ m, pr.next, plan.len - m, ckpt });
            return;
        };
        try pr.pushSegment(all, @intCast(s[1]));
        try pr.checkpoint(all, ckpt);
        if (i % 8 == 7 or i + 1 == plan.len) std.debug.print("  {d}/{d} segments, elapsed {d:.0}s\n", .{ i + 1, plan.len, secs(timer.read()) });
    }
    const t_segments = timer.lap();

    var root = try pr.bag();
    defer if (root) |*r| r.proof.deinit();
    const t_bag = timer.lap();
    const n = pr.next;
    var digest: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(std.mem.sliceAsBytes(all[0..n]), &digest, .{});
    const provenance = try std.fmt.allocPrint(a, "repo={s} stwo-zig={s} headers=0..{d} headers_sha256={x} created_unix={d} segments_s={d:.0} bag_s={d:.0}", .{ build_options.repo_commit, build_options.stwo_commit, n - 1, digest, std.time.timestamp(), secs(t_segments), secs(t_bag) });
    const c = try pr.chain(root, all, provenance);
    // Write first, then verify the file as read back from disk.
    try S.writeFileAtomic(out, try c.encode(a));
    std.debug.print("wrote {s} ({d} headers, {d} peaks)\n", .{ out, n, c.peaks.len });
    try verify(gpa, a, vk_path, out, if (n > 966143) core_min_work else 0);
    std.fs.cwd().deleteFile(ckpt) catch {};
}

fn verify(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, path: []const u8, min_work: ?u256) !void {
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var timer = try std.time.Timer.start();
    const bytes = try S.readFile(a, path);
    var c = try S.Chain.decode(gpa, a, bytes);
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    std.debug.print("VERIFIED {s} ({d} bytes) in {d:.2}s\n", .{ path, bytes.len, secs(timer.read()) });
    std.debug.print("  headers 0..{d} from Bitcoin's genesis block; {d} segments, {d} peaks; root {s}\n", .{ s.headers - 1, c.logs.len, c.peaks.len, @tagName(c.root_kind) });
    std.debug.print("  tip height {d}\n", .{s.tip_height});
    printHash("  tip hash   ", s.tip);
    std.debug.print("  chainwork  0x{x}\n", .{s.work});
    printWords("  MMR root T ", s.t);
    std.debug.print("  provenance {s}\n", .{c.provenance});
    if (min_work) |w| if (w != 0) {
        if (s.work < w) {
            std.debug.print("REJECTED: chainwork below the required minimum 0x{x}\n", .{w});
            return error.InsufficientWork;
        }
        std.debug.print("  chainwork >= required minimum 0x{x}{s}\n", .{ w, if (w == core_min_work) " (Bitcoin Core's nMinimumChainWork)" else "" });
    } else std.debug.print("  NOTE: compare the chainwork with a trusted minimum (--min-work); a valid proof alone does not show this is the real chain\n", .{});
}

fn compact(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, in: []const u8, out: []const u8, min_work: u256) !void {
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const bytes = try S.readFile(a, in);
    var c = try S.Chain.decode(gpa, a, bytes);
    defer c.deinit();
    _ = try S.verifyChain(gpa, a, tables, &vk, &c);
    const k = try c.compact();
    if (k.root_kind == c.root_kind) {
        std.debug.print("{s} is already one proof (root {s}): nothing to drop\n", .{ in, @tagName(c.root_kind) });
        return;
    }
    const small = try k.encode(a);
    try S.writeFileAtomic(out, small);
    std.debug.print("wrote {s}: {d} bytes, from {d} ({d} peak proofs dropped)\n", .{ out, small.len, bytes.len, c.peaks.len });
    try verify(gpa, a, vk_path, out, min_work);
}

fn inclusion(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, path: []const u8, headers_path: []const u8, height: usize) !void {
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    const all = try loadHeaderFile(a, headers_path);
    if (all.len < s.headers or height >= s.headers) return error.OutOfRange;
    const hashes = try a.alloc(HT.Words, s.headers);
    for (hashes, all[0..s.headers]) |*h, *hd| h.* = HT.blockHash(hd);
    const steps = try HT.inclusionProof(a, hashes, height);
    if (!try HT.verifyAt(a, hashes[height], steps, height, s.headers, s.t)) return error.InclusionFailed;
    printHash("block hash ", hashes[height]);
    std.debug.print("included at height {d} in T (verified file); path of {d} steps (sibling, side):\n", .{ height, steps.len });
    for (steps) |st| {
        printWords("  ", st.sibling);
        std.debug.print("    {s}\n", .{if (st.left) "left" else "right"});
    }
}

const PF = sb.block.proof_file;
const BS = sb.block.system;

fn blockFri(weak: bool) FriConfigV2 {
    return if (weak) PF.testFri() else PF.productionFri();
}

fn proveBlock(gpa: std.mem.Allocator, a: std.mem.Allocator, block_path: []const u8, undo_path: []const u8, headers_path: []const u8, height: u32, chain_path: []const u8, out: []const u8, weak: bool) !void {
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    const n = c.headers();
    c.deinit();
    const raw = try S.readFile(a, block_path);
    const undo: []const u8 = if (std.mem.eql(u8, undo_path, "-")) &.{1} else try S.readFile(a, undo_path);
    if (undo.len == 0 or undo[0] != 1) return error.BadUndoStream;
    const all = try loadHeaderFile(a, headers_path);
    if (height >= n or all.len < n) return error.HeightBeyondChain;
    if (raw.len < 80 or !std.mem.eql(u8, raw[0..80], &all[height])) return error.HeaderMismatch;
    const ctx = sb.block.checks.Ctx{ .height = height, .prev_mtp = PF.prevMtp(all, height), .anc = PF.ancestors(all, height) };
    var timer = try std.time.Timer.start();
    const airs = try BS.parseAirs(a);
    const b = try BS.buildFull(a, raw, undo, ctx, .{ .auto = true, .mtps = try BS.timeClaims(a, undo, all) });
    if (b.ntx > 1 and undo.len == 1) {
        std.debug.print("REJECTED: the block spends outputs; pass its undo stream (scripts/fetch_undo.py), not `-`\n", .{});
        return error.UndoRequired;
    }
    if (try BS.firstViolation(a, &airs, &b)) |v| {
        std.debug.print("REJECTED: {s} row {d} violates constraint {d} (the block or its undo data is invalid)\n", .{ BS.names[v.comp], v.row, v.constraint });
        return error.Unsatisfied;
    }
    if (try BS.unbalanced(a, &airs, &b)) |rel| {
        std.debug.print("REJECTED: relation {d} unbalanced\n", .{rel});
        return error.Unbalanced;
    }
    std.debug.print("block {d}: {d} bytes, {d} txs, undo {d} bytes, trace 2^{d} rows; witness in {d:.1}s\n", .{ height, raw.len, b.ntx, undo.len, b.log_size, secs(timer.lap()) });
    const fri = blockFri(weak);
    const proof = try PF.prove(a, &airs, &b, fri);
    std.debug.print("proved in {d:.1}s ({s})\n", .{ secs(timer.lap()), if (weak) "TEST STRENGTH, not secure" else "70 queries, 26 PoW bits" });
    const prov = try std.fmt.allocPrint(a, "starked-bitcoin {s}, stwo-zig {s}", .{ build_options.repo_commit, build_options.stwo_commit });
    const hashes = try a.alloc(HT.Words, n);
    for (hashes, all[0..n]) |*h, *hd| h.* = HT.blockHash(hd);
    const window = try PF.bindWindow(a, all, hashes, height);
    const bytes = try PF.encode(a, &.{ .log_size = b.log_size, .profile = b.profile, .pubs = b.pubs, .proof = proof, .provenance = prov, .chain_len = @intCast(n), .window = window });
    try S.writeFileAtomic(out, bytes);
    const f = try PF.decode(a, try S.readFile(a, out));
    try PF.verifyStark(a, &airs, &f, fri);
    std.debug.print("wrote {s} ({d} bytes), reloaded and verified in {d:.1}s\n", .{ out, bytes.len, secs(timer.lap()) });
}

const EP = sb.block.epoch;

fn pathOf(a: std.mem.Allocator, dir: []const u8, sub: []const u8, h: u32, ext: []const u8) ![]u8 {
    return std.fmt.allocPrint(a, "{s}/{s}/{d}.{s}", .{ dir, sub, h, ext });
}

const ER = sb.block.epoch_run;
const SizeChoice = ER.Size;

/// An epoch's start: genesis, or block `height` from the coin set after `height − 1` (`prev_set`).
const EpochFrom = struct {
    height: u32 = 0,
    prev_set: ?[]const u8 = null,
    /// prove-epoch size profile: by size (default: tiered from 2^12, uniform below), or forced with
    /// `--uniform` / `--tiered` (D-045).
    size: SizeChoice = .auto,
    /// prove-epoch-tree `--test-strength`: the block proofs were made at test strength.
    weak: bool = false,
    /// verify-epoch-tree/-wide/-root `--unpinned`: accept VKs that are not pinned (tests).
    unpinned: bool = false,
    /// verify-epoch `--jobs`: threads verifying block proofs (default: the CPU count).
    jobs: ?u32 = null,
    /// prove-epoch-root `--set-digests <prev> <fin>`: the sets' digests (hex; `-` for no previous set)
    /// instead of scanning the set files (a pod without them).
    digests: ?struct { prev: ?[32]u8, fin: [32]u8 } = null,
};

fn parseDigest(hex: []const u8) ![32]u8 {
    var d: [32]u8 = undefined;
    if (hex.len != 64) return error.BadDigest;
    _ = try std.fmt.hexToBytes(&d, hex);
    return d;
}

const EpochMode = enum { legacy, prepare, prepared };

fn proveEpoch(gpa: std.mem.Allocator, a: std.mem.Allocator, headers_path: []const u8, dir: []const u8, to: u32, chain_path: []const u8, weak: bool, from: EpochFrom, mode: EpochMode) !void {
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    const n = c.headers();
    c.deinit();
    const all = try loadHeaderFile(a, headers_path);
    const start: ER.From = .{ .height = from.height, .prev_set = from.prev_set };
    if (mode == .prepare) {
        const fin = try ER.writePrepared(a, all, @intCast(n), dir, start, to);
        std.debug.print("epoch {d}..{d}: wrote {s}/prepared-{d}.bin and set-{d}.bin ({d} coins, digest {x})\n", .{ start.height, to, dir, to, to, fin.count, &fin.digest });
        return;
    }
    const ep = if (mode == .prepared)
        try ER.loadPrepared(a, all, @intCast(n), dir, to)
    else
        try ER.load(a, all, @intCast(n), dir, start, to);
    const airs = try BS.parseAirs(a);
    const fri = blockFri(weak);
    const pdir = try std.fmt.allocPrint(a, "{s}/proofs", .{dir});
    std.fs.cwd().makePath(pdir) catch {};
    var timer = try std.time.Timer.start();
    for (0..ep.count()) |i| {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const ba = arena.allocator();
        const hh = ep.heights[i];
        const b = try ep.build(ba, i, from.size, false);
        const proof = try PF.prove(ba, &airs, &b, fri);
        try ep.writeProof(ba, i, try ep.encode(ba, i, &b, proof));
        if (hh % 50 == 0 or hh == to) std.debug.print("block {d}: proved ({d:.0}s so far)\n", .{ hh, secs(timer.read()) });
    }
    std.debug.print("epoch {d}..{d}: {d} block proofs, coin set of {d} coins\n", .{ ep.from, to, ep.count(), ep.fin.?.count });
}

fn verifyEpoch(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, dir: []const u8, to: u32, min_work: u256, weak: bool, from: EpochFrom) !void {
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    if (from.height > to) return error.EmptyEpoch;
    const init = try ER.loadInit(gpa, .{ .height = from.height, .prev_set = from.prev_set });
    const airs = try BS.parseAirs(a);
    const nb = to - from.height + 1;
    var roots = PF.PreRoots{ .airs = &airs, .fri = blockFri(weak) };
    // Only each proof's public inputs are kept: a proof file is decoded and verified in its own arena,
    // on `jobs` threads (the proofs are independent; the epoch's checks below use them in order).
    var w = VerifyWork{
        .gpa = gpa,
        .dir = dir,
        .from = from.height,
        .headers = s.headers,
        .t = s.t,
        .airs = &airs,
        .roots = &roots,
        .pubs = try a.alloc([BS.N_PUB]M31, nb),
        .hashes = try a.alloc([32]u8, nb),
        .commits = try a.alloc([32]u8, nb),
    };
    const jobs = @min(from.jobs orelse @as(u32, @intCast(std.Thread.getCpuCount() catch 1)), nb);
    const threads = try a.alloc(std.Thread, jobs - 1);
    for (threads) |*th| th.* = try std.Thread.spawn(.{}, VerifyWork.run, .{&w});
    w.run();
    for (threads) |th| th.join();
    if (w.err) |e| {
        std.debug.print("REJECTED: block {d}: {s}\n", .{ w.err_height, @errorName(e) });
        return e;
    }
    const pubs = w.pubs;
    const hashes = w.hashes;
    const commits = w.commits;
    var nin: u64 = 0;
    for (pubs) |*p| nin += p[sb.block.coin.PUB_NIN].toU32();
    const set_path = try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ dir, to });
    const fin_info = try SF.scan(gpa, set_path, null);
    const ch = EP.challenge(EP.seedFrom(from.height, to, if (init.info) |x| x.digest else null, fin_info.digest, hashes, commits));
    var sum = @import("stwo_core").fields.qm31.QM31.zero();
    for (pubs, 0..) |p, i| {
        try EP.checkPubs(&p, ch, from.height + @as(u32, @intCast(i)));
        sum = sum.add(EP.partialSum(&p));
    }
    std.debug.print("{d} block proofs verified on {d} threads, challenge recomputed from their hashes and commitments ({d:.1}s)\n", .{ nb, jobs, secs(timer.lap()) });
    const init_count: u64 = if (init.info) |x| x.count else 0;
    // Events below p: initial + created + spent + final (the creations are at most the outputs).
    if (nin + fin_info.count + init_count >= 1 << 30) return error.EpochTooLarge;
    // The initial set counts as created (Spec/UtxoEpochFrom.lean).
    if (init.info) |x| sum = sum.add(try sumSet(gpa, from.prev_set.?, ch, x.digest));
    const fin = try sumSet(gpa, set_path, ch, fin_info.digest);
    if (!sum.eql(fin)) {
        std.debug.print("REJECTED: the blocks' coin events do not end at this coin set\n", .{});
        return error.EpochUnbalanced;
    }
    if (init.info) |x| std.debug.print("  from the set after block {d}: {d} coins, hash_serialized {x}\n", .{ from.height - 1, x.count, x.hash });
    std.debug.print("VERIFIED epoch {d}..{d}: the coin set after block {d} is {d} coins ({d} inputs spent in the epoch)\n", .{ from.height, to, to, fin_info.count, nin });
    std.debug.print("  total amount     {d} sat\n", .{fin_info.amount});
    std.debug.print("  hash_serialized  {x}  (Core's HASH_SERIALIZED of this set)\n", .{fin_info.hash});
}

const SF = sb.block.set_file;
const M31 = @import("stwo_core").fields.m31.M31;

/// verify-epoch's block proofs, shared by its threads: each takes the next index, checks that proof
/// (window, STARK, statement) in its own arena and fills that index's slots. The first failure (the
/// lowest height among those seen) stops the others from taking more.
const VerifyWork = struct {
    gpa: std.mem.Allocator,
    dir: []const u8,
    from: u32,
    headers: usize,
    t: HT.Words,
    airs: *const [BS.N_COMP]sb.air.ir.Air,
    roots: *PF.PreRoots,
    pubs: [][BS.N_PUB]M31,
    hashes: [][32]u8,
    commits: [][32]u8,
    next: std.atomic.Value(usize) = .init(0),
    failed: std.atomic.Value(bool) = .init(false),
    mutex: std.Thread.Mutex = .{},
    err: ?anyerror = null,
    err_height: u32 = 0,

    fn run(w: *VerifyWork) void {
        while (!w.failed.load(.acquire)) {
            const i = w.next.fetchAdd(1, .monotonic);
            if (i >= w.pubs.len) return;
            const hh = w.from + @as(u32, @intCast(i));
            w.one(i, hh) catch |e| {
                w.mutex.lock();
                defer w.mutex.unlock();
                if (w.err == null or hh < w.err_height) {
                    w.err = e;
                    w.err_height = hh;
                }
                w.failed.store(true, .release);
            };
        }
    }

    fn one(w: *VerifyWork, i: usize, hh: u32) !void {
        var arena = std.heap.ArenaAllocator.init(w.gpa);
        defer arena.deinit();
        const pa = arena.allocator();
        const f = try PF.decode(pa, try S.readFile(pa, try pathOf(pa, w.dir, "proofs", hh, "sbblock")));
        const window = try PF.checkWindow(pa, &f, w.headers, w.t);
        try PF.verifyStarkRoots(pa, w.gpa, w.roots, &f);
        const st = try PF.checkPubs(&f.pubs, window);
        if (st.height != hh) return error.WrongHeight;
        var h1: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(&window[window.len - 1], &h1, .{});
        std.crypto.hash.sha2.Sha256.hash(&h1, &w.hashes[i], .{});
        w.commits[i] = st.commitment;
        w.pubs[i] = f.pubs;
    }
};

/// A set file's fractions under `ch` (a second, streamed pass); its digest must be the one the challenge
/// was derived from (the file did not change between the passes).
fn sumSet(gpa: std.mem.Allocator, path: []const u8, ch: sb.block.coin.Challenge, digest: [32]u8) !@import("stwo_core").fields.qm31.QM31 {
    const r = try SF.sum(gpa, path, ch);
    if (!std.mem.eql(u8, &r.digest, &digest)) return error.SetChanged;
    return r.sum;
}

const BF = sb.recursion.block_forest;

fn proveEpochTree(gpa: std.mem.Allocator, a: std.mem.Allocator, headers_path: []const u8, dir: []const u8, to: u32, chain_path: []const u8, from: EpochFrom) !void {
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    const n = c.headers();
    c.deinit();
    const all = try loadHeaderFile(a, headers_path);
    if (to >= n or all.len < n) return error.HeightBeyondChain;
    if (from.height > to) return error.EmptyEpoch;
    const nb = to - from.height + 1;
    const files = try a.alloc(PF.File, nb);
    for (files, 0..) |*f, i| f.* = try PF.decode(a, try S.readFile(a, try pathOf(a, dir, "proofs", from.height + @as(u32, @intCast(i)), "sbblock")));
    const airs = try BS.parseAirs(a);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var timer = try std.time.Timer.start();
    const bfri = blockFri(from.weak);
    var su = try BF.setup(gpa, a, tables, &airs, files, bfri);
    defer su.shape.deinit(gpa);
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/blockvk.bin", .{dir}), try su.vk.encode(a));
    std.debug.print("setup: shape and block VK in {d:.1}s\n", .{secs(timer.lap())});
    const leaves = try a.alloc(HT.Words, n);
    for (leaves, all[0..n]) |*h, *hd| h.* = HT.blockHash(hd);
    const forest = try BF.proveForest(gpa, a, tables, &su.shape, &airs, files, from.height, bfri, leaves);
    defer for (forest.roots) |*r| r.proved.proof.deinit();
    const out = try std.fmt.allocPrint(a, "{s}/forest-{d}.bin", .{ dir, to });
    try S.writeFileAtomic(out, try forest.encode(a));
    std.debug.print("epoch {d}..{d}: {d} blocks in {d} recursion trees, written to {s} ({d:.0}s)\n", .{ from.height, to, nb, forest.roots.len, out, secs(timer.read()) });
}

fn verifyEpochTree(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, dir: []const u8, to: u32, min_work: u256, from: EpochFrom) !void {
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const bvk = try BF.Vk.decode(try readPinnedVk(a, .block, try std.fmt.allocPrint(a, "{s}/blockvk.bin", .{dir}), from.unpinned));
    var forest = try BF.Forest.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/forest-{d}.bin", .{ dir, to })));
    defer for (forest.roots) |*r| r.proved.proof.deinit();
    if (forest.from != from.height or forest.to != to) return error.WrongEpoch;
    const init = try ER.loadInit(gpa, .{ .height = from.height, .prev_set = from.prev_set });
    const set_path = try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ dir, to });
    const fin_info = try SF.scan(gpa, set_path, null);
    const v = try BF.verifyForest(gpa, a, tables, &bvk, &forest, s.headers, s.t, if (init.info) |x| x.digest else null, fin_info.digest);
    std.debug.print("{d} recursion trees verified: blocks {d}..{d}, the challenge from the seed over their roots, the block hashes the chain's ({d:.1}s)\n", .{ forest.roots.len, from.height, to, secs(timer.lap()) });
    const init_count: u64 = if (init.info) |x| x.count else 0;
    if (v.nin + fin_info.count + init_count >= 1 << 30) return error.EpochTooLarge;
    var sum = v.sum;
    if (init.info) |x| sum = sum.add(try sumSet(gpa, from.prev_set.?, v.challenge, x.digest));
    const fin = try sumSet(gpa, set_path, v.challenge, fin_info.digest);
    if (!sum.eql(fin)) {
        std.debug.print("REJECTED: the blocks' coin events do not end at this coin set\n", .{});
        return error.EpochUnbalanced;
    }
    std.debug.print("VERIFIED epoch {d}..{d} (recursion): the coin set after block {d} is {d} coins ({d} inputs spent)\n", .{ from.height, to, to, fin_info.count, v.nin });
    std.debug.print("  total amount     {d} sat\n", .{fin_info.amount});
    std.debug.print("  hash_serialized  {x}\n", .{fin_info.hash});
}

const BT = sb.recursion.block_tree;
const br_mod = sb.recursion.block_rec;

fn proveEpochWide(gpa: std.mem.Allocator, a: std.mem.Allocator, headers_path: []const u8, dir: []const u8, to: u32, chain_path: []const u8, from: EpochFrom) !void {
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    const n = c.headers();
    c.deinit();
    const all = try loadHeaderFile(a, headers_path);
    if (to >= n or all.len < n) return error.HeightBeyondChain;
    if (from.height > to) return error.EmptyEpoch;
    const nb = to - from.height + 1;
    var timer = try std.time.Timer.start();
    const keys = try BT.epochKeys(a, .{ .dir = dir }, from.height, nb);
    const airs = try BS.parseAirs(a);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const bfri = blockFri(from.weak);
    var roots = PF.PreRoots{ .airs = &airs, .fri = bfri };
    var shapes = try BT.Shapes.init(gpa, &tables.table, try BT.leafStart(gpa, a, &airs, keys.firsts, bfri, &roots), BT.circuitFri());
    defer shapes.deinit(gpa);
    const tvk = try BT.loadOrSetupVk(gpa, a, tables, &airs, keys.firsts, bfri, &roots, &shapes, .{ .dir = dir });
    std.debug.print("setup: {d} block sizes, leaves at 2^{d}, nodes at 2^{d}; tree VK in {d:.1}s\n", .{ keys.firsts.len, tvk.leaf_log, tvk.node_log, secs(timer.lap()) });
    const leaves = try a.alloc(HT.Words, n);
    for (leaves, all[0..n]) |*h, *hd| h.* = HT.blockHash(hd);
    var prover: BT.CpuProver = .{ .gpa = gpa, .tables = tables, .shapes = &shapes, .airs = &airs, .bfri = bfri, .roots = &roots };
    const forest = try BT.proveForest(&prover, gpa, a, .{ .dir = dir }, from.height, keys.logs, leaves);
    defer for (forest.roots) |*r| r.proved.proof.deinit();
    const out = try std.fmt.allocPrint(a, "{s}/forestk-{d}.bin", .{ dir, to });
    try S.writeFileAtomic(out, try forest.encode(a));
    std.debug.print("epoch {d}..{d}: {d} blocks in {d} recursion trees (wide nodes), written to {s} ({d:.0}s)\n", .{ from.height, to, nb, forest.roots.len, out, secs(timer.read()) });
}

const ERoot = sb.recursion.epoch_root;

/// The epoch root over `prove-epoch-wide`'s forest: one-block roots lifted (a one-child node), the root
/// circuit checked against the native digest, then proved and verified on the CPU (Mac-sized epochs; a
/// GPU driver for real ones). Needs both sets' digests: `<dir>/set-<to>.bin` and `--from`'s set.
/// An epoch's root inputs: its shapes, forest, and the forest's roots as node-shaped children (one-block
/// roots lifted), with the epoch's set digests. Owned by `a` (pointers stay valid); `deinit` frees the
/// shapes and the proofs.
const RootInputs = struct {
    shapes: BT.Shapes,
    forest: BT.Forest,
    lifted: []br_mod.Proved,
    n_lifted: usize,
    children: []*const br_mod.Proved,
    ep: ERoot.Epoch,
    logs: []const u8,

    fn deinit(self: *RootInputs, gpa: std.mem.Allocator) void {
        for (self.lifted[0..self.n_lifted]) |*p| p.proof.deinit();
        for (self.forest.roots) |*r| r.proved.proof.deinit();
        self.shapes.deinit(gpa);
    }
};

fn rootInputs(gpa: std.mem.Allocator, a: std.mem.Allocator, tables: *const L.Tables, dir: []const u8, to: u32, from: EpochFrom) !*RootInputs {
    var timer = try std.time.Timer.start();
    // The size keys as the forest records them, and one block proof per key.
    const forest = try BT.Forest.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/forestk-{d}.bin", .{ dir, to })));
    if (forest.from != from.height or forest.to != to or forest.logs.len != to - from.height + 1) return error.WrongEpoch;
    const keys = .{ .logs = forest.logs, .firsts = try BT.firstsOf(a, .{ .dir = dir }, from.height, forest.logs) };
    const airs = try a.create([BS.N_COMP]sb.air.ir.Air);
    airs.* = try BS.parseAirs(a);
    const bfri = blockFri(from.weak);
    const roots = try a.create(PF.PreRoots);
    roots.* = .{ .airs = airs, .fri = bfri };
    const ri = try a.create(RootInputs);
    ri.shapes = try BT.Shapes.init(gpa, &tables.table, try BT.leafStart(gpa, a, airs, keys.firsts, bfri, roots), BT.circuitFri());
    errdefer ri.shapes.deinit(gpa);
    ri.logs = keys.logs;
    ri.forest = forest;
    ri.ep = if (from.digests) |d| blk: {
        if ((d.prev != null) != (from.height != 0)) return error.PrevSetRequired;
        break :blk .{ .from = from.height, .to = to, .prev = d.prev, .fin = d.fin };
    } else blk: {
        const init = try ER.loadInit(gpa, .{ .height = from.height, .prev_set = from.prev_set });
        const fin_info = try SF.scan(gpa, try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ dir, to }), null);
        break :blk .{ .from = from.height, .to = to, .prev = if (init.info) |x| x.digest else null, .fin = fin_info.digest };
    };
    std.debug.print("epoch {d}..{d}: {d} forest roots; set digests {s} ({d:.1}s)\n", .{ from.height, to, ri.forest.roots.len, if (from.digests != null) "given" else "scanned", secs(timer.lap()) });
    // One-block roots are leaf-shaped: lift them to the node shape (the slice never moves).
    ri.lifted = try a.alloc(br_mod.Proved, ri.forest.roots.len);
    ri.n_lifted = 0;
    ri.children = try a.alloc(*const br_mod.Proved, ri.forest.roots.len);
    for (ri.forest.roots, ri.children) |*r, *c| {
        if (r.k == 0) {
            const view = ri.shapes.nodeView(.over_leaves);
            ri.lifted[ri.n_lifted] = try sb.recursion.block_node_k.prove(gpa, a, tables, 0, &view, &.{&r.proved});
            c.* = &ri.lifted[ri.n_lifted];
            ri.n_lifted += 1;
            std.debug.print("  root at {d} (one block) lifted ({d:.1}s)\n", .{ r.x, secs(timer.lap()) });
        } else c.* = &r.proved;
    }
    return ri;
}

const EJ = sb.recursion.epoch_join;

/// `join-demo <dir1> <to1> <dir2> <from2> <to2> <prev-set-2>` (Mac test): epoch 0..to1 (from genesis)
/// and epoch from2..to2 (from the set after from2 − 1) as roots at one shape, and the base join over
/// them: satisfied, output digest = the native join's, proved and verified.
fn joinDemo(gpa: std.mem.Allocator, a: std.mem.Allocator, dir1: []const u8, to1: u32, dir2: []const u8, from2: u32, to2: u32, prev2: []const u8) !void {
    var timer = try std.time.Timer.start();
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const r1 = try rootInputs(gpa, a, tables, dir1, to1, .{});
    defer r1.deinit(gpa);
    const r2 = try rootInputs(gpa, a, tables, dir2, to2, .{ .height = from2, .prev_set = prev2 });
    defer r2.deinit(gpa);
    if (!std.meta.eql(r1.shapes.node.target, r2.shapes.node.target)) return error.NodeShapesDiffer;
    const fri = BT.circuitFri();
    const nsh = &r1.shapes.node.shared;
    // The chain's root shape: both roots' natural sizes, elementwise.
    const target = (try ERoot.naturalSize(gpa, &tables.table, r1.children.len, false, nsh)).elementwiseMax(try ERoot.naturalSize(gpa, &tables.table, r2.children.len, true, nsh));
    var p1 = try ERoot.proveRootAt(gpa, a, tables, nsh, fri, r1.children, r1.ep, true, target);
    defer if (p1.proof) |*p| p.deinit();
    var p2 = try ERoot.proveRootAt(gpa, a, tables, nsh, fri, r2.children, r2.ep, true, target);
    defer if (p2.proof) |*p| p.deinit();
    std.debug.print("both roots proved at one shape ({d:.1}s)\n", .{secs(timer.lap())});
    var rshared = try EJ.sharedFor(gpa, target, fri);
    defer rshared.deinit(gpa);
    const left = try EJ.childOf(a, &p1.proof.?, &rshared, .{ .root = .{ .key = p1.key, .ep = r1.ep, .rest = p1.rest } });
    const right = try EJ.childOf(a, &p2.proof.?, &rshared, .{ .root = .{ .key = p2.key, .ep = r2.ep, .rest = p2.rest } });
    var j = try EJ.proveJoin(gpa, a, tables, .base_genesis, left, p1.proof.?.circuit_hash, right, p2.proof.?.circuit_hash, fri, null, true);
    defer if (j.proof) |*p| p.deinit();
    std.debug.print("base join over epochs 0..{d} and {d}..{d}: {d} vars, satisfied, output digest = the native one; proved and verified ({d:.1}s), {d} bytes\n", .{ to1, from2, to2, j.n_vars, secs(timer.lap()), j.proof.?.bytes.len });
    std.debug.print("  range {d}..{d}, start set genesis, end set {any}\n", .{ j.open.a, j.open.b, j.open.end });
}

/// One epoch of a chain on the command line: `<dir>:<to>` (from genesis) or
/// `<dir>:<to>:<from>:<prev-set.bin>`, optionally followed by `#<prev-hex|->,<fin-hex>` (the sets'
/// digests, for a prover without the set files).
const ChainSpec = struct { dir: []const u8, to: u32, from: EpochFrom };

fn parseChainSpec(s: []const u8) !ChainSpec {
    var body = s;
    var digests: ?[]const u8 = null;
    if (std.mem.indexOfScalar(u8, s, '#')) |h| {
        body = s[0..h];
        digests = s[h + 1 ..];
    }
    var it = std.mem.splitScalar(u8, body, ':');
    const dir = it.next() orelse return error.BadSpec;
    const to = try parseU32(it.next() orelse return error.BadSpec);
    var from: EpochFrom = .{};
    if (it.next()) |f| {
        from.height = try parseU32(f);
        from.prev_set = it.next() orelse return error.BadSpec;
    }
    if (it.next() != null) return error.BadSpec;
    if (digests) |d| {
        var dit = std.mem.splitScalar(u8, d, ',');
        const p = dit.next() orelse return error.BadSpec;
        const f = dit.next() orelse return error.BadSpec;
        from.digests = .{ .prev = if (std.mem.eql(u8, p, "-")) null else try parseDigest(p), .fin = try parseDigest(f) };
    }
    return .{ .dir = dir, .to = to, .from = from };
}

/// The public part of an epoch's root over `ri`'s children: the children (aligned subtrees, block-hash
/// roots, paths), the summed partial sum and input count, the challenge.
fn rootHead(a: std.mem.Allocator, ri: *const RootInputs) !ERoot.Head {
    const n = ri.children.len;
    const kids = try a.alloc(ERoot.Child, n);
    for (kids, ri.forest.roots) |*k, fr| {
        k.* = .{ .x = fr.x, .k = fr.k, .hash_root = undefined, .path = fr.path };
        @memcpy(&k.hash_root, fr.proved.sum[19..35]);
    }
    const hs = try a.alloc([8]u32, n);
    const ks = try a.alloc([8]u32, n);
    const ss = try a.alloc(br_mod.Summary, n);
    for (ri.children, hs, ks, ss) |c, *h, *k, *x| {
        h.* = c.proof.circuit_hash;
        k.* = c.key;
        x.* = c.sum;
    }
    const want = ERoot.expected(hs, ks, ss, ri.ep);
    var head: ERoot.Head = .{ .from = ri.ep.from, .to = ri.ep.to, .logs = ri.logs, .children = kids, .s = want.s, .nin = want.nin, .challenge = undefined };
    @memcpy(&head.challenge, ri.children[0].sum[7..19]);
    return head;
}

/// The two heads encode to the same bytes.
fn sameHead(a: std.mem.Allocator, x: *const ERoot.Head, y: *const ERoot.Head) !bool {
    var ex: S.Enc = .{ .a = a };
    var ey: S.Enc = .{ .a = a };
    try x.encode(&ex);
    try y.encode(&ey);
    return std.mem.eql(u8, ex.buf.items, ey.buf.items);
}

/// `prove-chain <vk> <file.sbchain> <out-dir> [--max-m M] <epoch>...` (epochs as `ChainSpec`, in chain
/// order, each with `prove-epoch-wide`'s forest and tree VK in its dir): the chain's shapes (the root
/// shape for up to `M` children, default the most any epoch has) and VK (`<out>/joinvk.bin`), each
/// epoch's root at the root shape (`<out>/root-<to>.bin`, reused when present), then the joins, one
/// epoch at a time: `<out>/chain-<to>.bin` after each, itself a chain proof up to that epoch.
fn proveChain(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, out: []const u8, max_m_opt: ?usize, specs: []const ChainSpec) !void {
    var timer = try std.time.Timer.start();
    if (specs.len < 2) return error.NeedTwoEpochs;
    try std.fs.cwd().makePath(out);
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const n = specs.len;
    const ris = try a.alloc(*RootInputs, n);
    var n_ri: usize = 0;
    defer for (ris[0..n_ri]) |ri| ri.deinit(gpa);
    const tvks = try a.alloc(BT.Vk, n);
    var max_m: usize = 0;
    for (specs, ris, tvks) |sp, *ri, *tvk| {
        ri.* = try rootInputs(gpa, a, tables, sp.dir, sp.to, sp.from);
        n_ri += 1;
        tvk.* = try BT.Vk.decode(try S.readFile(a, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{sp.dir})));
        max_m = @max(max_m, ri.*.children.len);
    }
    if (max_m_opt) |m| {
        if (m < max_m) return error.MaxMTooSmall;
        max_m = m;
    }
    const fri = BT.circuitFri();
    // The node configurations, each once.
    var shareds: std.ArrayList(*const @TypeOf(ris[0].shapes.node.shared)) = .empty;
    var tags: std.ArrayList([8]u32) = .empty;
    for (ris, tvks) |ri, *tvk| {
        const tag = EJ.nodeTag(tvk);
        if (for (tags.items) |t| {
            if (std.mem.eql(u32, &t, &tag)) break true;
        } else false) continue;
        try tags.append(a, tag);
        try shareds.append(a, &ri.shapes.node.shared);
    }
    const rtarget = try EJ.rootTarget(gpa, &tables.table, max_m, shareds.items);
    var js = try EJ.Shapes.init(gpa, &tables.table, rtarget, fri);
    defer js.deinit(gpa);
    const setups = try a.alloc(EJ.EpochSetup, n);
    for (setups, ris, tvks) |*st, ri, *tvk| st.* = .{ .tshapes = &ri.shapes, .tvk = tvk, .m = ri.children.len, .prev = ri.ep.prev != null };
    const jvk = try EJ.setupVk(gpa, a, tables, &js, setups);
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/joinvk.bin", .{out}), try jvk.encode(a));
    std.debug.print("chain shapes: roots (up to {d} children) at 2^{d}, joins at 2^{d}; {d} node shape(s); join VK {s}/joinvk.bin ({d:.1}s)\n", .{ max_m, jvk.root_log, jvk.join_log, tags.items.len, out, secs(timer.lap()) });
    // The epoch roots at the root shape.
    const files = try a.alloc(ERoot.File, n);
    var n_files: usize = 0;
    defer for (files[0..n_files]) |*f| f.proof.deinit();
    const opens = try a.alloc(EJ.RootOpen, n);
    for (ris, tvks, files, opens, 0..) |ri, *tvk, *f, *o, i| {
        const entry = try jvk.rootFor(ri.children.len, ri.ep.prev != null, EJ.nodeTag(tvk));
        const path = try std.fmt.allocPrint(a, "{s}/root-{d}.bin", .{ out, ri.ep.to });
        const head = try rootHead(a, ri);
        // A root file already there (this run's, or the epoch's own root when it is at the chain's
        // root shape) is reused when its public part is this run's (the paths in this chain file's
        // header tree included); any other is proved again.
        const reused = if (S.readFile(a, path)) |bytes| blk: {
            var g = ERoot.File.decode(gpa, a, bytes) catch break :blk false;
            if (std.mem.eql(u32, &g.proof.request.preprocessed_root, &entry.id.root) and std.mem.eql(u32, &g.proof.circuit_hash, &entry.id.hash) and try sameHead(a, &g.head, &head)) {
                f.* = g;
                break :blk true;
            }
            g.proof.deinit();
            std.debug.print("  epoch {d}: {s} is not at the chain's root shape or not over these inputs (paths: this chain file's): proving again\n", .{ i, path });
            break :blk false;
        } else |_| false;
        if (reused) {
            n_files += 1;
            std.debug.print("  epoch {d}: root {s} (reused)\n", .{ i, path });
        } else {
            const r = try ERoot.proveRootAt(gpa, a, tables, &ri.shapes.node.shared, fri, ri.children, ri.ep, true, js.root.target);
            f.* = .{ .head = head, .proof = r.proof.? };
            n_files += 1;
            try S.writeFileAtomic(path, try f.encode(a));
            std.debug.print("  epoch {d}: {d}..{d}, {d} children, root proved at the root shape, {s} ({d:.1}s)\n", .{ i, ri.ep.from, ri.ep.to, ri.children.len, path, secs(timer.lap()) });
        }
        const op = try ERoot.openHead(a, tvk, entry.lift.hash, &f.head, ri.ep, s.headers, s.t);
        o.* = .{ .key = op.key, .ep = ri.ep, .rest = op.rest };
    }
    // The joins, one epoch at a time.
    const heads = try a.alloc(ERoot.Head, n);
    for (heads, files) |*h, f| h.* = f.head;
    var left = try EJ.childOf(a, &files[0].proof, &js.root.shared, .{ .root = opens[0] });
    var lh = files[0].proof.circuit_hash;
    var prev_join: ?L.CircuitProof = null;
    defer if (prev_join) |*p| p.deinit();
    for (1..n) |i| {
        const v = EJ.variantAt(i, ris[0].ep);
        left.shared = js.leftShared(v);
        const right = try EJ.childOf(a, &files[i].proof, &js.root.shared, .{ .root = opens[i] });
        const j = try EJ.proveJoin(gpa, a, tables, v, left, lh, right, files[i].proof.circuit_hash, fri, js.join.target, true);
        const cf: EJ.ChainFile = .{ .heads = heads[0 .. i + 1], .proof = j.proof.? };
        const path = try std.fmt.allocPrint(a, "{s}/chain-{d}.bin", .{ out, ris[i].ep.to });
        const bytes = try cf.encode(a);
        try S.writeFileAtomic(path, bytes);
        std.debug.print("  join {d} ({s}): blocks {d}..{d} in one proof, {s}, {d} bytes ({d:.1}s)\n", .{ i, @tagName(v), j.open.a, j.open.b, path, bytes.len, secs(timer.lap()) });
        if (prev_join) |*p| p.deinit();
        prev_join = j.proof.?;
        left = try EJ.childOf(a, &prev_join.?, &js.join.shared, .{ .join = j.open });
        lh = prev_join.?.circuit_hash;
    }
}

/// `setup-vks <out-dir> [--max-m M] [--test-strength] <dir>:<to>[:<from>:<prev-set>]...`: the epoch
/// layers' VKs remade from public inputs alone: each epoch's forest (its size keys) and one block
/// proof per key from `<dir>/proofs` (as prove-chain reads them), and the circuit programs in this
/// binary. No proof is made. Writes `<out>/tree-<to>.vk` and `<out>/root-<to>.vk` per epoch and, for
/// two or more epochs, `<out>/join.vk` (the chain's shapes as prove-chain sets them), and says which
/// equal a pinned VK (vk/epoch/): this is how a pinned VK is checked to be the honest circuits'.
fn setupVks(gpa: std.mem.Allocator, a: std.mem.Allocator, out: []const u8, max_m_opt: ?usize, weak: bool, specs: []const ChainSpec) !void {
    var timer = try std.time.Timer.start();
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    try std.fs.cwd().makePath(out);
    const airs = try a.create([BS.N_COMP]sb.air.ir.Air);
    airs.* = try BS.parseAirs(a);
    const bfri = blockFri(weak);
    const roots = try a.create(PF.PreRoots);
    roots.* = .{ .airs = airs, .fri = bfri };
    const n = specs.len;
    const shapes = try a.alloc(BT.Shapes, n);
    var n_shapes: usize = 0;
    defer for (shapes[0..n_shapes]) |*sh| sh.deinit(gpa);
    const tvks = try a.alloc(BT.Vk, n);
    const setups = try a.alloc(EJ.EpochSetup, n);
    var max_m: usize = 0;
    var all_pinned = true;
    for (specs, shapes, tvks, setups) |sp, *sh, *tvk, *st| {
        const forest = try BT.Forest.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/forestk-{d}.bin", .{ sp.dir, sp.to })));
        defer for (forest.roots) |*r| r.proved.proof.deinit();
        if (forest.from != sp.from.height or forest.to != sp.to) return error.WrongEpoch;
        const firsts = try BT.firstsOf(a, .{ .dir = sp.dir }, sp.from.height, forest.logs);
        const su = try BT.setup(gpa, a, tables, airs, firsts, bfri, roots);
        sh.* = su.shapes;
        n_shapes += 1;
        tvk.* = su.vk;
        const m = forest.roots.len;
        const prev = sp.from.height != 0;
        st.* = .{ .tshapes = sh, .tvk = tvk, .m = m, .prev = prev };
        max_m = @max(max_m, m);
        all_pinned = try writeVk(a, .tree, try std.fmt.allocPrint(a, "{s}/tree-{d}.vk", .{ out, sp.to }), try tvk.encode(a)) and all_pinned;
        const rvk = try ERoot.setupVk(gpa, tables, sh, m, prev);
        all_pinned = try writeVk(a, .root, try std.fmt.allocPrint(a, "{s}/root-{d}.vk", .{ out, sp.to }), try rvk.encode(a)) and all_pinned;
        std.debug.print("  epoch {d}..{d}: {d} size keys, {d} children ({d:.1}s)\n", .{ sp.from.height, sp.to, firsts.len, m, secs(timer.lap()) });
    }
    if (n >= 2) {
        if (max_m_opt) |m| {
            if (m < max_m) return error.MaxMTooSmall;
            max_m = m;
        }
        // As prove-chain: the node configurations, each once; the root and join shapes; the VK.
        var shareds: std.ArrayList(*const @TypeOf(shapes[0].node.shared)) = .empty;
        var tags: std.ArrayList([8]u32) = .empty;
        for (shapes, tvks) |*sh, *tvk| {
            const tag = EJ.nodeTag(tvk);
            if (for (tags.items) |t| {
                if (std.mem.eql(u32, &t, &tag)) break true;
            } else false) continue;
            try tags.append(a, tag);
            try shareds.append(a, &sh.node.shared);
        }
        var js = try EJ.Shapes.init(gpa, &tables.table, try EJ.rootTarget(gpa, &tables.table, max_m, shareds.items), BT.circuitFri());
        defer js.deinit(gpa);
        const jvk = try EJ.setupVk(gpa, a, tables, &js, setups);
        all_pinned = try writeVk(a, .join, try std.fmt.allocPrint(a, "{s}/join.vk", .{out}), try jvk.encode(a)) and all_pinned;
        std.debug.print("  chain: roots (up to {d} children) at 2^{d}, joins at 2^{d} ({d:.1}s)\n", .{ max_m, jvk.root_log, jvk.join_log, secs(timer.lap()) });
    }
    std.debug.print("{s}\n", .{if (all_pinned) "every VK remade equals a pinned one" else "some VKs remade are not pinned (see above)"});
}

/// Writes a remade VK and says whether it is a pinned one.
fn writeVk(a: std.mem.Allocator, kind: VkKind, path: []const u8, bytes: []const u8) !bool {
    _ = a;
    try S.writeFileAtomic(path, bytes);
    if (pinnedName(kind, bytes)) |name| {
        std.debug.print("{s} VK {s}: equals the pinned {s}\n", .{ @tagName(kind), path, name });
        return true;
    }
    std.debug.print("{s} VK {s}: not pinned\n", .{ @tagName(kind), path });
    return false;
}

/// `set-pass-model <set.bin> [--per N]`: the coin-set pass's native model (`block.set_pass`) over a set
/// file in segments of N records (default 23,000): its facts, which must equal `scan`'s, and its sizing.
fn setPassModel(gpa: std.mem.Allocator, path: []const u8, per: u32) !void {
    var timer = try std.time.Timer.start();
    const SP = sb.block.set_pass;
    const chs = [_]sb.block.coin.Challenge{sb.block.epoch.challenge(@splat(7))};
    const f = try SP.runFile(gpa, path, &chs, per);
    std.debug.print("{s}: {d} coins, amount {d} sat, highest coin at {d}\n", .{ path, f.count, f.amount, f.max_height });
    std.debug.print("  hash_serialized {x}\n  digest          {x}\n", .{ f.hash, f.digest });
    std.debug.print("  file {d} bytes ({d} Blake2s blocks), TxOutSer {d} bytes ({d} SHA-256 blocks); {d} segments of {d} records ({d:.1}s)\n", .{ f.file_bytes, f.b2_blocks, f.sha_bytes, f.sha_blocks, (f.count + per - 1) / per, per, secs(timer.lap()) });
}

/// `verify-chain <vk> <file.sbchain> <out-dir> <epoch>...`: the chain proof `<out>/chain-<to>.bin` (to:
/// the last epoch's) under `<out>/joinvk.bin`, each epoch's tree VK from its dir, and each epoch's
/// balance against its sets (the previous set given, the final `<dir>/set-<to>.bin`).
fn verifyChainCmd(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, out: []const u8, min_work: u256, unpinned: bool, set_proofs: bool, specs: []const ChainSpec) !void {
    if (set_proofs) return verifyChainSetProofs(gpa, a, vk_path, chain_path, out, min_work, unpinned, specs, &.{}, null);
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const jvk = try EJ.Vk.decode(a, try readPinnedVk(a, .join, try std.fmt.allocPrint(a, "{s}/joinvk.bin", .{out}), unpinned));
    var file = try EJ.ChainFile.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/chain-{d}.bin", .{ out, specs[specs.len - 1].to })));
    defer file.proof.deinit();
    const ins = try a.alloc(EJ.EpochIn, specs.len);
    const tvks = try a.alloc(BT.Vk, specs.len);
    const inits = try a.alloc(@TypeOf(try ER.loadInit(gpa, .{})), specs.len);
    const fins = try a.alloc(@TypeOf(try SF.scan(gpa, "", null)), specs.len);
    for (specs, ins, tvks, inits, fins) |sp, *in, *tvk, *init, *fin| {
        tvk.* = try BT.Vk.decode(try readPinnedVk(a, .tree, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{sp.dir}), unpinned));
        init.* = try ER.loadInit(gpa, .{ .height = sp.from.height, .prev_set = sp.from.prev_set });
        fin.* = try SF.scan(gpa, try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ sp.dir, sp.to }), null);
        in.* = .{ .tvk = tvk, .ep = .{ .from = sp.from.height, .to = sp.to, .prev = if (init.info) |x| x.digest else null, .fin = fin.digest } };
    }
    const vs = try EJ.verifyChain(gpa, a, tables, &jvk, &file, ins, s.headers, s.t);
    std.debug.print("chain of epochs verified: ONE proof for blocks {d}..{d} ({d} epochs joined), the block hashes the chain's ({d:.1}s)\n", .{ specs[0].from.height, specs[specs.len - 1].to, specs.len, secs(timer.lap()) });
    for (specs, vs, inits, fins) |sp, v, init, fin| {
        const init_count: u64 = if (init.info) |x| x.count else 0;
        if (v.nin + fin.count + init_count >= 1 << 30) return error.EpochTooLarge;
        var sum = v.sum;
        if (init.info) |x| sum = sum.add(try sumSet(gpa, sp.from.prev_set.?, v.challenge, x.digest));
        const set_path = try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ sp.dir, sp.to });
        if (!sum.eql(try sumSet(gpa, set_path, v.challenge, fin.digest))) {
            std.debug.print("REJECTED: epoch {d}..{d}: the blocks' coin events do not end at its coin set\n", .{ sp.from.height, sp.to });
            return error.EpochUnbalanced;
        }
        std.debug.print("  epoch {d}..{d} balanced: {d} coins after block {d} ({d} inputs spent)\n", .{ sp.from.height, sp.to, fin.count, sp.to, v.nin });
    }
    const last = fins[fins.len - 1];
    std.debug.print("VERIFIED blocks {d}..{d} as one chain proof: the coin set after block {d} is {d} coins\n", .{ specs[0].from.height, specs[specs.len - 1].to, specs[specs.len - 1].to, last.count });
    std.debug.print("  total amount     {d} sat\n", .{last.amount});
    std.debug.print("  hash_serialized  {x}  (Core's HASH_SERIALIZED of this set)\n", .{last.hash});
}

fn proveEpochRoot(gpa: std.mem.Allocator, a: std.mem.Allocator, headers_path: []const u8, dir: []const u8, to: u32, chain_path: []const u8, from: EpochFrom) !void {
    _ = headers_path;
    _ = chain_path;
    var timer = try std.time.Timer.start();
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const ri = try rootInputs(gpa, a, tables, dir, to, from);
    defer ri.deinit(gpa);
    const shapes = &ri.shapes;
    const forest = &ri.forest;
    const keys = .{ .logs = ri.logs };
    const ep = ri.ep;
    const children = ri.children;
    const ch = try ERoot.challengeOf(blk: {
        const sums = try a.alloc(br_mod.Summary, children.len);
        for (sums, children) |*s, c| s.* = c.sum;
        break :blk sums;
    }, ep);
    std.debug.print("  native challenge from the seed over the roots: gamma {any}\n", .{ch.gamma});
    var r = try ERoot.proveRoot(gpa, a, tables, &shapes.node.shared, BT.circuitFri(), children, ep, true);
    defer if (r.proof) |*p| p.deinit();
    std.debug.print("epoch root: {d} children, {d} vars, satisfied, output digest = the native one; proved and verified ({d:.1}s), {d} bytes\n", .{ children.len, r.n_vars, secs(timer.lap()), r.proof.?.bytes.len });
    const rvk = try ERoot.setupVk(gpa, tables, shapes, children.len, ep.prev != null);
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/rootvk.bin", .{dir}), try rvk.encode(a));
    const kids = try a.alloc(ERoot.Child, children.len);
    for (kids, forest.roots) |*k, fr| {
        k.* = .{ .x = fr.x, .k = fr.k, .hash_root = undefined, .path = fr.path };
        @memcpy(&k.hash_root, fr.proved.sum[19..35]);
    }
    var file: ERoot.File = .{ .head = .{ .from = from.height, .to = to, .logs = keys.logs, .children = kids, .s = undefined, .nin = children[0].sum[6], .challenge = undefined }, .proof = r.proof.? };
    const want = blk: {
        const hs = try a.alloc([8]u32, children.len);
        const ks = try a.alloc([8]u32, children.len);
        const ss = try a.alloc(br_mod.Summary, children.len);
        for (children, hs, ks, ss) |c, *h, *k, *x| {
            h.* = c.proof.circuit_hash;
            k.* = c.key;
            x.* = c.sum;
        }
        break :blk ERoot.expected(hs, ks, ss, ep);
    };
    file.head.s = want.s;
    file.head.nin = want.nin;
    @memcpy(&file.head.challenge, children[0].sum[7..19]);
    const out = try std.fmt.allocPrint(a, "{s}/epochroot-{d}.bin", .{ dir, to });
    try S.writeFileAtomic(out, try file.encode(a));
    std.debug.print("root VK {s}/rootvk.bin (root at 2^{d}); epoch root proof written to {s}\n", .{ dir, rvk.root_log, out });
}

fn verifyEpochRoot(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, dir: []const u8, to: u32, min_work: u256, from: EpochFrom) !void {
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const tvk = try BT.Vk.decode(try readPinnedVk(a, .tree, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{dir}), from.unpinned));
    const rvk = try ERoot.RootVk.decode(try readPinnedVk(a, .root, try std.fmt.allocPrint(a, "{s}/rootvk.bin", .{dir}), from.unpinned));
    var file = try ERoot.File.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/epochroot-{d}.bin", .{ dir, to })));
    defer file.proof.deinit();
    const init = try ER.loadInit(gpa, .{ .height = from.height, .prev_set = from.prev_set });
    const set_path = try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ dir, to });
    const fin_info = try SF.scan(gpa, set_path, null);
    const ep: ERoot.Epoch = .{ .from = from.height, .to = to, .prev = if (init.info) |x| x.digest else null, .fin = fin_info.digest };
    const v = try ERoot.verify(gpa, a, tables, &tvk, &rvk, &file, ep, s.headers, s.t);
    std.debug.print("epoch root verified: ONE proof for blocks {d}..{d} ({d} subtrees), the seed and the challenge in-circuit, the block hashes the chain's ({d:.1}s)\n", .{ from.height, to, file.head.children.len, secs(timer.lap()) });
    const init_count: u64 = if (init.info) |x| x.count else 0;
    if (v.nin + fin_info.count + init_count >= 1 << 30) return error.EpochTooLarge;
    var sum = v.sum;
    if (init.info) |x| sum = sum.add(try sumSet(gpa, from.prev_set.?, v.challenge, x.digest));
    const fin = try sumSet(gpa, set_path, v.challenge, fin_info.digest);
    if (!sum.eql(fin)) {
        std.debug.print("REJECTED: the blocks' coin events do not end at this coin set\n", .{});
        return error.EpochUnbalanced;
    }
    if (init.info) |x| std.debug.print("  from the set after block {d}: {d} coins, hash_serialized {x}\n", .{ from.height - 1, x.count, x.hash });
    std.debug.print("VERIFIED epoch {d}..{d} (one root proof): the coin set after block {d} is {d} coins ({d} inputs spent)\n", .{ from.height, to, to, fin_info.count, v.nin });
    std.debug.print("  total amount     {d} sat\n", .{fin_info.amount});
    std.debug.print("  hash_serialized  {x}  (Core's HASH_SERIALIZED of this set)\n", .{fin_info.hash});
}

fn verifyEpochWide(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, dir: []const u8, to: u32, min_work: u256, from: EpochFrom) !void {
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const tvk = try BT.Vk.decode(try readPinnedVk(a, .tree, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{dir}), from.unpinned));
    var forest = try BT.Forest.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/forestk-{d}.bin", .{ dir, to })));
    defer for (forest.roots) |*r| r.proved.proof.deinit();
    if (forest.from != from.height or forest.to != to) return error.WrongEpoch;
    const init = try ER.loadInit(gpa, .{ .height = from.height, .prev_set = from.prev_set });
    const set_path = try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ dir, to });
    const fin_info = try SF.scan(gpa, set_path, null);
    const v = try BT.verifyForest(gpa, a, tables, &tvk, &forest, s.headers, s.t, if (init.info) |x| x.digest else null, fin_info.digest);
    std.debug.print("{d} recursion trees (wide nodes) verified: blocks {d}..{d}, the challenge from the seed over their roots, the block hashes the chain's ({d:.1}s)\n", .{ forest.roots.len, from.height, to, secs(timer.lap()) });
    const init_count: u64 = if (init.info) |x| x.count else 0;
    if (v.nin + fin_info.count + init_count >= 1 << 30) return error.EpochTooLarge;
    var sum = v.sum;
    if (init.info) |x| sum = sum.add(try sumSet(gpa, from.prev_set.?, v.challenge, x.digest));
    const fin = try sumSet(gpa, set_path, v.challenge, fin_info.digest);
    if (!sum.eql(fin)) {
        std.debug.print("REJECTED: the blocks' coin events do not end at this coin set\n", .{});
        return error.EpochUnbalanced;
    }
    if (init.info) |x| std.debug.print("  from the set after block {d}: {d} coins, hash_serialized {x}\n", .{ from.height - 1, x.count, x.hash });
    std.debug.print("VERIFIED epoch {d}..{d} (recursion, wide nodes): the coin set after block {d} is {d} coins ({d} inputs spent)\n", .{ from.height, to, to, fin_info.count, v.nin });
    std.debug.print("  total amount     {d} sat\n", .{fin_info.amount});
    std.debug.print("  hash_serialized  {x}  (Core's HASH_SERIALIZED of this set)\n", .{fin_info.hash});
}

fn rebindBlock(gpa: std.mem.Allocator, a: std.mem.Allocator, in_path: []const u8, headers_path: []const u8, chain_path: []const u8, out: []const u8) !void {
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    const n = c.headers();
    c.deinit();
    var f = try PF.decode(a, try S.readFile(a, in_path));
    const all = try loadHeaderFile(a, headers_path);
    if (all.len < n) return error.HeadersShorterThanChain;
    const hashes = try a.alloc(HT.Words, n);
    for (hashes, all[0..n]) |*h, *hd| h.* = HT.blockHash(hd);
    const height = f.pubs[2].toU32();
    // The block's header must stay the same: the proof's public block hash fixes it.
    const want = BS.hashLimbs(&all[height]);
    for (0..16) |j| if (!f.pubs[BS.PUB_HASH + j].eql(want[j])) return error.BlockHashMismatch;
    f.window = try PF.bindWindow(a, all, hashes, height);
    f.chain_len = @intCast(n);
    try S.writeFileAtomic(out, try PF.encode(a, &f));
    std.debug.print("rebound {s} to a chain of {d} headers: {s}\n", .{ in_path, n, out });
}

/// `rebind-forest <vk> <in forestk-*.bin> <headers.bin> <file.sbchain> <out>`: the forest's root paths
/// recomputed in a longer chain's header tree. The paths are native data (the epoch root checks them
/// against the chain's root, its circuits never see them), so an epoch proved against an older chain
/// file joins under a newer one after this, with no proof redone. Each subtree's block-hash root is
/// checked against the new chain proof's root.
fn rebindForest(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, in_path: []const u8, headers_path: []const u8, chain_path: []const u8, out: []const u8) !void {
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    const all = try loadHeaderFile(a, headers_path);
    if (all.len < s.headers) return error.HeadersShorterThanChain;
    const hashes = try a.alloc(HT.Words, s.headers);
    for (hashes, all[0..s.headers]) |*h, *hd| h.* = HT.blockHash(hd);
    var paths = try HT.Paths.init(a, hashes);
    defer paths.deinit(a);
    var f = try BT.Forest.decode(gpa, a, try S.readFile(a, in_path));
    if (f.to >= s.headers) return error.BeyondChain;
    const roots = try a.dupe(BT.Root, f.roots);
    for (roots) |*r| {
        const full = try paths.proof(a, r.x);
        if (full.len < r.k) return error.BadPath;
        var w: HT.Words = undefined;
        for (&w, 0..) |*q, i| q.* = r.proved.sum[19 + 2 * i].toU32() | (r.proved.sum[19 + 2 * i + 1].toU32() << 16);
        if (!HT.verifyInclusion(w, full[r.k..], s.t)) return error.HashesNotTheChain;
        r.path = full[r.k..];
    }
    f.roots = roots;
    try S.writeFileAtomic(out, try f.encode(a));
    std.debug.print("rebound {s} ({d} roots, blocks {d}..{d}) to a chain of {d} headers: {s}\n", .{ in_path, roots.len, f.from, f.to, s.headers, out });
}

fn verifyBlock(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, block_path: []const u8, min_work: u256, weak: bool) !void {
    var timer = try std.time.Timer.start();
    // 1. The chain proof.
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) {
        std.debug.print("REJECTED: chainwork 0x{x} below the required minimum 0x{x}\n", .{ s.work, min_work });
        return error.InsufficientWork;
    }
    std.debug.print("chain proof verified: headers 0..{d}, chainwork 0x{x}{s} ({d:.1}s)\n", .{ s.headers - 1, s.work, if (min_work == 0) " (minimum-work check DISABLED)" else "", secs(timer.lap()) });
    // 2. The block file: its headers against the chain's MMR root, its STARK, its public inputs.
    const airs = try BS.parseAirs(a);
    const f = try PF.decode(a, try S.readFile(a, block_path));
    const window = try PF.checkWindow(a, &f, s.headers, s.t);
    try PF.verifyStark(a, &airs, &f, blockFri(weak));
    const st = try PF.checkPubs(&f.pubs, window);
    std.debug.print("VERIFIED block proof {s} ({s}) in {d:.1}s\n", .{ block_path, if (weak) "TEST STRENGTH, not secure" else "70 queries, 26 PoW bits", secs(timer.lap()) });
    printHash("  block hash  ", HT.blockHash(&window[window.len - 1]));
    std.debug.print("  height      {d} (header and {d} predecessors included in the chain's MMR root)\n  block       {d} bytes, {d} transactions\n", .{ st.height, window.len - 1, st.block_len, st.ntx });
    std.debug.print("  valid under Core's CheckBlock (without proof of work, which the chain proof covers) and\n  ContextualCheckBlock, given no repeated prevout (M3b)\n", .{});
    std.debug.print("  undo        {d} bytes (committed, not checked: M3b)\n  commitment  {x}  (blake2s(undo))\n", .{ st.undo_len, st.commitment });
    std.debug.print("  provenance  {s}\n", .{f.provenance});
}

fn info(gpa: std.mem.Allocator, a: std.mem.Allocator, path: []const u8) !void {
    const bytes = try S.readFile(a, path);
    var c = try S.Chain.decode(gpa, a, bytes);
    defer c.deinit();
    std.debug.print("{s}: {d} bytes, NOT verified (use `verify`)\n", .{ path, bytes.len });
    printWords("  VK digest   ", c.vk_digest);
    std.debug.print("  FRI         queries {d}, pow {d}; segment logs up to {d}\n", .{ c.fri.n_queries, c.fri.pow_bits, c.max_log });
    std.debug.print("  headers     0..{d} in {d} segments; {d} peaks; root {s}\n", .{ c.headers() - 1, c.logs.len, c.peaks.len, @tagName(c.root_kind) });
    var counts = [_]usize{0} ** 21;
    for (c.logs) |l| counts[l] += 1;
    std.debug.print("  segment logs", .{});
    for (counts, 0..) |n, l| if (n > 0) std.debug.print(" {d}x{d}", .{ n, l });
    std.debug.print("\n  peaks (headers each):", .{});
    for (c.peaks) |p| std.debug.print(" {d}", .{sb.recursion.node.headerCount(p.pubs)});
    std.debug.print("\n  provenance  {s}\n", .{c.provenance});
}

// ---------------------------------------------------------------------------------------------
// The coin-set pass (docs/design/set-pass.md, steps 4–5)

const ST = sb.recursion.set_tree;
const SSG = sb.block.set_seg;

/// Production component logs of a segment (bytes, tables, pending, records, fingerprints, Blake2s words,
/// Blake2s, `TxOutSer`, SHA-256, leaf words, leaf Blake2s, tree). The Merkle leaves' Blake2s binds (88 rows
/// per 64-byte block, ~2 blocks per coin): 2^23 rows hold ~47k coins; records then fit 2^16 (the tree's
/// 2^15 bottom nodes, 88 rows each, fit 2^23).
const default_set_logs: ST.Logs = .{ 23, 8, 6, 16, 22, 21, 23, 23, 23, 22, 23, 23 };

/// Core's assumeUTXO `hash_serialized` anchors (`src/kernel/chainparams.cpp`, mainnet; line 211 at
/// commit `c067aa71`, the copy in `data/core-src`): the set after each height, as printed by Core.
const set_anchors = [_]struct { height: u32, hash: []const u8 }{
    .{ .height = 935000, .hash = "e4b90ef9eae834f56c4b64d2d50143cee10ad87994c614d7d04125e2a6025050" },
};

fn setFris(weak: bool) struct { seg: FriConfigV2, circuit: FriConfigV2 } {
    if (weak) return .{ .seg = PF.testFri(), .circuit = FriConfigV2.init(10, 0, 1, 3, 1) catch unreachable };
    return .{ .seg = PF.productionFri(), .circuit = BF.circuitFri() };
}

fn setDigestOf(gpa: std.mem.Allocator, path: []const u8) ![32]u8 {
    return (try SF.scan(gpa, path, null)).digest;
}

/// An epoch's challenge, from its forest's roots and its sets' digests (as the epoch root derives it).
fn epochChallenge(gpa: std.mem.Allocator, a: std.mem.Allocator, sp: ChainSpec) !sb.block.coin.Challenge {
    const f = try BT.Forest.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/forestk-{d}.bin", .{ sp.dir, sp.to })));
    defer for (f.roots) |*r| r.proved.proof.deinit();
    const sums = try a.alloc(sb.recursion.block_rec.Summary, f.roots.len);
    for (sums, f.roots) |*x, r| x.* = r.proved.sum;
    const prev: ?[32]u8 = if (sp.from.prev_set) |ps| try setDigestOf(gpa, ps) else null;
    const fin = try setDigestOf(gpa, try std.fmt.allocPrint(a, "{s}/set-{d}.bin", .{ sp.dir, sp.to }));
    return ERoot.challengeOf(sums, .{ .from = sp.from.height, .to = sp.to, .prev = prev, .fin = fin });
}

/// `set-challenge <epoch> <out.bin>` writes the epoch's challenge (`set_tree.encodeChallenge`), for the GPU
/// set drivers (`cuda-set`), which do not read the forest or the sets' digests.
/// `prove-set <set.bin> <epoch> <work-dir>`: the pass over `set.bin` under the epoch's challenge;
/// writes `<work-dir>/pass.bin` and `<work-dir>/setvk.bin` (segments under `<work-dir>/seg`).
fn proveSet(gpa: std.mem.Allocator, a: std.mem.Allocator, set_path: []const u8, sp: ChainSpec, work: []const u8, weak: bool, logs: ST.Logs) !void {
    var timer = try std.time.Timer.start();
    const ch = try epochChallenge(gpa, a, sp);
    const file = try S.readFile(a, set_path);
    const airs = try SSG.parseAirs(a);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const fr = setFris(weak);
    var r = try ST.provePass(gpa, a, tables, &airs, file, ch, logs, fr.seg, fr.circuit, work);
    defer r.shape.deinit(gpa);
    defer r.pass.root.proof.deinit();
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/setvk.bin", .{work}), try r.vk.encode(a));
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/pass.bin", .{work}), try ST.encodePass(a, &r.pass));
    const facts = try ST.verifyPass(gpa, tables, &r.vk, &r.pass, ch);
    std.debug.print("set pass proved ({d:.1}s): {d} coins, digest {x}\n", .{ secs(timer.lap()), facts.count, facts.digest });
}

/// The set pass at `<work-dir>` under the epoch's challenge: verified, its facts.
fn openPass(gpa: std.mem.Allocator, a: std.mem.Allocator, tables: *const L.Tables, work: []const u8, ch: sb.block.coin.Challenge, unpinned: bool) !ST.Facts {
    const vk = try ST.Vk.decode(try readPinnedVk(a, .set, try std.fmt.allocPrint(a, "{s}/setvk.bin", .{work}), unpinned));
    var p = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{work})));
    defer p.root.proof.deinit();
    return ST.verifyPass(gpa, tables, &vk, &p, ch);
}

fn printFacts(f: ST.Facts) void {
    std.debug.print("  coins {d}, amount {d} sat, highest coin height {d}\n  digest           {x}\n  hash_serialized  {x}\n", .{ f.count, f.amount, f.max_height, f.digest, f.hash });
}

fn verifySet(gpa: std.mem.Allocator, a: std.mem.Allocator, work: []const u8, sp: ChainSpec, unpinned: bool) !void {
    const ch = try epochChallenge(gpa, a, sp);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const f = try openPass(gpa, a, tables, work, ch, unpinned);
    std.debug.print("VERIFIED set pass {s}\n", .{work});
    printFacts(f);
}

/// The final state's facts without the root (the digests the chain proof's challenge is built from).
fn passFacts(gpa: std.mem.Allocator, a: std.mem.Allocator, work: []const u8) !ST.Facts {
    var p = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{work})));
    defer p.root.proof.deinit();
    return ST.factsOf(&p);
}

/// `verify-chain --set-proofs`: as `verify-chain`, with each epoch's sets given by set-pass proofs instead
/// of set files (`<dir>/pass-<to>` for the final set, `<dir>/pass-<from−1>` for the previous one), each
/// under the epoch's challenge; the chain's start set against Core's assumeUTXO anchor when it has one.
fn verifyChainSetProofs(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, out: []const u8, min_work: u256, unpinned: bool, specs: []const ChainSpec, member_paths: []const []const u8, witness_script: ?[]const u8) !void {
    const members = try readMembers(a, member_paths, witness_script);
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const jvk = try EJ.Vk.decode(a, try readPinnedVk(a, .join, try std.fmt.allocPrint(a, "{s}/joinvk.bin", .{out}), unpinned));
    var file = try EJ.ChainFile.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/chain-{d}.bin", .{ out, specs[specs.len - 1].to })));
    defer file.proof.deinit();
    const ins = try a.alloc(EJ.EpochIn, specs.len);
    const tvks = try a.alloc(BT.Vk, specs.len);
    const works = try a.alloc(struct { fin: []const u8, prev: ?[]const u8 }, specs.len);
    for (specs, ins, tvks, works) |sp, *in, *tvk, *w| {
        if (sp.from.height == 0 and sp.from.prev_set != null) return error.GenesisHasNoPrevSet;
        if (sp.from.height != 0 and sp.from.prev_set == null) return error.PrevSetRequired;
        tvk.* = try BT.Vk.decode(try readPinnedVk(a, .tree, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{sp.dir}), unpinned));
        w.* = .{
            .fin = try std.fmt.allocPrint(a, "{s}/pass-{d}", .{ sp.dir, sp.to }),
            .prev = if (sp.from.height != 0) try std.fmt.allocPrint(a, "{s}/pass-{d}", .{ sp.dir, sp.from.height - 1 }) else null,
        };
        // The digests the challenge binds, as the passes' final states give them (each pass is then
        // verified under that challenge).
        const fin = try passFacts(gpa, a, w.fin);
        const prev: ?[32]u8 = if (w.prev) |p| (try passFacts(gpa, a, p)).digest else null;
        in.* = .{ .tvk = tvk, .ep = .{ .from = sp.from.height, .to = sp.to, .prev = prev, .fin = fin.digest } };
    }
    const vs = try EJ.verifyChain(gpa, a, tables, &jvk, &file, ins, s.headers, s.t);
    std.debug.print("chain of epochs verified: ONE proof for blocks {d}..{d} ({d} epochs joined), the block hashes the chain's ({d:.1}s)\n", .{ specs[0].from.height, specs[specs.len - 1].to, specs.len, secs(timer.lap()) });
    var last: ST.Facts = undefined;
    for (specs, vs, works, 0..) |sp, v, w, idx| {
        const fin = try openPass(gpa, a, tables, w.fin, v.challenge, unpinned);
        var sum = v.sum;
        var init_count: u64 = 0;
        if (w.prev) |p| {
            const prev = try openPass(gpa, a, tables, p, v.challenge, unpinned);
            if (prev.max_height >= sp.from.height) return error.PrevSetTooNew;
            if (idx > 0) {
                // The previous epoch's final set is this one's start set (same digest, bound by the joins).
                if (!std.mem.eql(u8, &prev.digest, &(try passFacts(gpa, a, works[idx - 1].fin)).digest)) return error.SetsDoNotLink;
            } else for (set_anchors) |an| if (an.height + 1 == sp.from.height) {
                var want: [32]u8 = undefined;
                _ = try std.fmt.hexToBytes(&want, an.hash);
                if (!std.mem.eql(u8, &prev.hash, &want)) {
                    std.debug.print("REJECTED: the set after block {d} is not Core's assumeUTXO set\n", .{an.height});
                    return error.AnchorMismatch;
                }
                std.debug.print("  start set after block {d}: Core's assumeUTXO hash_serialized\n", .{an.height});
            };
            sum = sum.add(prev.sum);
            init_count = prev.count;
        }
        if (v.nin + fin.count + init_count >= 1 << 30) return error.EpochTooLarge;
        if (!sum.eql(fin.sum)) {
            std.debug.print("REJECTED: epoch {d}..{d}: the blocks' coin events do not end at its coin set\n", .{ sp.from.height, sp.to });
            return error.EpochUnbalanced;
        }
        std.debug.print("  epoch {d}..{d} balanced (set-pass proofs): {d} coins after block {d} ({d} inputs spent)\n", .{ sp.from.height, sp.to, fin.count, sp.to, v.nin });
        last = fin;
    }
    std.debug.print("VERIFIED blocks {d}..{d} as one chain proof, sets by set-pass proofs: the coin set after block {d} is {d} coins\n", .{ specs[0].from.height, specs[specs.len - 1].to, specs[specs.len - 1].to, last.count });
    std.debug.print("  total amount     {d} sat\n", .{last.amount});
    std.debug.print("  hash_serialized  {x}  (Core's HASH_SERIALIZED of this set)\n", .{last.hash});
    if (members.len != 0) {
        std.debug.print("coins in the set after block {d}:\n", .{specs[specs.len - 1].to});
        try checkMembers(members, last, witness_script);
    }
}

// ---------------------------------------------------------------------------------------------
// The chain seal (docs/design/chain-seal.md)

const CS = sb.recursion.chain_seal;

/// Eight little-endian words as their 32 bytes (a digest, for printing).
fn wordBytes(w: [8]u32) [32]u8 {
    var b: [32]u8 = undefined;
    for (w, 0..) |x, i| std.mem.writeInt(u32, b[4 * i ..][0..4], x, .little);
    return b;
}

/// The seal's epochs as `verify-chain --set-proofs` builds them: each epoch's tree VK and its set digests
/// from the passes' final states (`<dir>/pass-<to>`, `<dir>/pass-<from−1>`).
fn sealEpochIns(gpa: std.mem.Allocator, a: std.mem.Allocator, specs: []const ChainSpec, unpinned: bool) ![]EJ.EpochIn {
    const ins = try a.alloc(EJ.EpochIn, specs.len);
    for (specs, ins) |sp, *in| {
        if (sp.from.height == 0 and sp.from.prev_set != null) return error.GenesisHasNoPrevSet;
        if (sp.from.height != 0 and sp.from.prev_set == null) return error.PrevSetRequired;
        const tvk = try a.create(BT.Vk);
        tvk.* = try BT.Vk.decode(try readPinnedVk(a, .tree, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{sp.dir}), unpinned));
        const fin = try passFacts(gpa, a, try std.fmt.allocPrint(a, "{s}/pass-{d}", .{ sp.dir, sp.to }));
        const prev: ?[32]u8 = if (sp.from.height != 0) (try passFacts(gpa, a, try std.fmt.allocPrint(a, "{s}/pass-{d}", .{ sp.dir, sp.from.height - 1 }))).digest else null;
        in.* = .{ .tvk = tvk, .ep = .{ .from = sp.from.height, .to = sp.to, .prev = prev, .fin = fin.digest } };
    }
    return ins;
}

/// `prove-seal <vk> <file.sbchain> <out-dir> <epoch>...`: one proof over the chain's last join
/// (`<out>/chain-<to>.bin`), every epoch's set passes and the heads: `<out>/seal-<to>.bin`, and the
/// seal's VK `<out>/sealvk.bin` (its identity over these children's shapes).
fn proveSeal(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, out: []const u8, unpinned: bool, paths: ?usize, specs: []const ChainSpec) !void {
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const s = try S.verifyChain(gpa, a, tables, &vk, &c);
    std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    const to = specs[specs.len - 1].to;
    const jvk = try EJ.Vk.decode(a, try readPinnedVk(a, .join, try std.fmt.allocPrint(a, "{s}/joinvk.bin", .{out}), unpinned));
    var file = try EJ.ChainFile.decode(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/chain-{d}.bin", .{ out, to })));
    defer file.proof.deinit();
    const ins = try sealEpochIns(gpa, a, specs, unpinned);
    const r = try EJ.replay(a, &jvk, file.heads, ins, s.headers, s.t);
    const n = specs.len;
    const gen = ins[0].ep.prev == null;
    const ms = try a.alloc(u32, n);
    const epochs = try a.alloc(CS.EpochIn, n);
    for (epochs, r.opens, file.heads, ms) |*e, o, *h, *m| {
        m.* = @intCast(h.children.len);
        const roots = try a.alloc([16]M31, h.children.len);
        for (roots, h.children) |*x, ch| x.* = ch.hash_root;
        e.* = .{ .open = o, .pubs = .{ .s = h.s, .nin = h.nin, .challenge = h.challenge, .hash_roots = roots } };
    }
    std.debug.print("chain replayed: blocks {d}..{d}, {d} epochs ({d:.1}s)\n", .{ r.join.a, r.join.b, n, secs(timer.lap()) });
    // The set children, in the seal's order: each pass decoded and verified under its epoch's challenge.
    const S_ = CS.nSets(n, gen);
    const passes = try a.alloc(ST.Pass, S_);
    var n_passes: usize = 0;
    defer for (passes[0..n_passes]) |*p| p.root.proof.deinit();
    const children = try a.alloc(CS.SetChild, S_);
    const pubs = try a.alloc(CS.SetPublic, S_);
    var svk: ?ST.Vk = null;
    var svk_bytes: []const u8 = &.{};
    for (specs, r.verified, 0..) |sp, v, i| {
        const names = [2]?[]const u8{
            if (CS.hasStart(gen, i)) try std.fmt.allocPrint(a, "{s}/pass-{d}", .{ sp.dir, sp.from.height - 1 }) else null,
            try std.fmt.allocPrint(a, "{s}/pass-{d}", .{ sp.dir, sp.to }),
        };
        for (names) |name| {
            const work = name orelse continue;
            const vk_bytes = try readPinnedVk(a, .set, try std.fmt.allocPrint(a, "{s}/setvk.bin", .{work}), unpinned);
            const this_vk = try ST.Vk.decode(vk_bytes);
            if (svk) |x| {
                if (!std.meta.eql(x, this_vk)) return error.SetVksDiffer;
            } else {
                svk = this_vk;
                svk_bytes = vk_bytes;
            }
            const k = n_passes;
            passes[k] = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{work})));
            n_passes += 1;
            const facts = try ST.verifyPass(gpa, tables, &svk.?, &passes[k], v.challenge);
            children[k] = try CS.setChildOf(gpa, a, &passes[k]);
            pubs[k] = .{ .k = passes[k].k, .count = passes[k].count, .final = passes[k].final, .mroot = facts.root };
            std.debug.print("  set child {d}: {s} verified under epoch {d}..{d}'s challenge: {d} coins ({d:.1}s)\n", .{ k, work, sp.from.height, sp.to, facts.count, secs(timer.lap()) });
        }
    }
    const fri = BT.circuitFri();
    // With the header chain in-circuit (D-052): its root proof, key, each child's position and path.
    var tp: ?CS.TProve = null;
    if (paths) |d| {
        const root = c.rootProved() orelse return error.NoRoot;
        if (!sb.recursion.node.requestPinned(vk.node, &root.proof.request)) return error.ConfigNotPinned;
        const ex = try S.rootExpect(a, &vk, &c);
        var pos: std.ArrayList([2]u32) = .empty;
        var pins: std.ArrayList(CS.PathIn) = .empty;
        try pins.append(a, try pathIn(a, c.genesis));
        for (file.heads) |*h| for (h.children) |ch| {
            try pos.append(a, .{ ch.x, ch.k });
            try pins.append(a, try pathIn(a, ch.path));
        };
        tp = .{ .d = d, .proof = &root.proof, .pubs = root.pubs, .key = ex.key, .pos = pos.items, .paths = pins.items };
    }
    var proved = CS.prove(gpa, a, tables, ms, &r.join, &file.proof, children, epochs, fri, tp) catch |e| {
        if (e == error.CheckOnly) return;
        return e;
    };
    defer proved.proof.deinit();
    std.debug.print("seal proved: {d} variables, trace 2^{d} ({d:.1}s)\n", .{ proved.n_vars, proved.trace_log, secs(timer.lap()) });
    var jshared = try CS.sharedOf(gpa, &file.proof);
    defer jshared.deinit(gpa);
    const seal_vk = if (paths) |d| blk: {
        var hs = try CS.sharedOfId(gpa, vk.node);
        defer hs.deinit(gpa);
        break :blk try CS.setupVkT(gpa, a, tables, ms, gen, &jshared, &children[0].shared, &hs, d, fri);
    } else try CS.setupVk(gpa, a, tables, ms, gen, &jshared, &children[0].shared, fri);
    if (!std.mem.eql(u32, &seal_vk.id.root, &proved.proof.request.preprocessed_root) or !std.mem.eql(u32, &seal_vk.id.hash, &proved.proof.circuit_hash) or seal_vk.trace_log != proved.trace_log) return error.SealIdentityMismatch;
    const vk_path_out = try std.fmt.allocPrint(a, "{s}/sealvk.bin", .{out});
    const vk_bytes = try seal_vk.encode(a);
    try S.writeFileAtomic(vk_path_out, vk_bytes);
    std.debug.print("seal VK {s}: trace 2^{d}, {s} ({d:.1}s)\n", .{ vk_path_out, seal_vk.trace_log, if (pinnedName(.seal, vk_bytes)) |nm| nm else "not pinned", secs(timer.lap()) });
    const hdr: ?CS.HdrFacts = if (proved.open.t) |t| .{ .tip = t.tip, .height = t.height, .work = t.work } else null;
    const sf: CS.File = .{ .heads = file.heads, .setvk = svk_bytes, .sets = pubs, .proof = proved.proof, .hdr = hdr };
    const path = try std.fmt.allocPrint(a, "{s}/seal-{d}.bin", .{ out, to });
    const bytes = try sf.encode(a);
    try S.writeFileAtomic(path, bytes);
    std.debug.print("SEALED blocks {d}..{d}: {s}, {d} bytes; the coin set after block {d} is {d} coins, {d} sat, Merkle root {x}\n", .{ proved.open.a, proved.open.b, path, bytes.len, to, proved.open.count, proved.open.amount, wordBytes(proved.open.mroot) });
}

/// `setup-seal-vk <out-dir> <chain-<to>.bin> <joinvk> <pass-dir>`: the seal VK remade from public inputs
/// alone: the epochs' child counts and genesis flag from the chain file's heads, the join's and the set
/// tree's verifier configurations from their proofs' requests (each accepted only when its preprocessed
/// root and PCS configuration are the pinned VK's: `<joinvk>`, `<pass-dir>/setvk.bin`), and the seal
/// program in this binary. No proof is made. Writes `<out>/seal.vk` and says whether it is the pinned one.
fn setupSealVk(gpa: std.mem.Allocator, a: std.mem.Allocator, out: []const u8, chain_file: []const u8, joinvk: []const u8, pass_dir: []const u8, t: ?struct { d: usize, vk: []const u8 }) !void {
    var timer = try std.time.Timer.start();
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    try std.fs.cwd().makePath(out);
    const jvk = try EJ.Vk.decode(a, try readPinnedVk(a, .join, joinvk, false));
    var file = try EJ.ChainFile.decode(gpa, a, try S.readFile(a, chain_file));
    defer file.proof.deinit();
    const n = file.heads.len;
    const ms = try a.alloc(u32, n);
    for (ms, file.heads) |*m, *h| m.* = @intCast(h.children.len);
    const gen = file.heads[0].from == 0;
    var jshared = try CS.pinnedSharedOf(gpa, &file.proof, &jvk.join, jvk.fri, jvk.join_log);
    defer jshared.deinit(gpa);
    const svk = try ST.Vk.decode(try readPinnedVk(a, .set, try std.fmt.allocPrint(a, "{s}/setvk.bin", .{pass_dir}), false));
    var pass = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{pass_dir})));
    defer pass.root.proof.deinit();
    var sshared = try CS.pinnedSharedOf(gpa, &pass.root.proof, &.{ svk.leaf, svk.node }, svk.fri, svk.trace_log);
    defer sshared.deinit(gpa);
    std.debug.print("  children: the join (pinned {s}) and the set tree (pinned set VK), {d} epochs of {any} children{s} ({d:.1}s)\n", .{ joinvk, n, ms, if (gen) ", from genesis" else "", secs(timer.lap()) });
    // SEAL-T (D-052): the header root's config comes from the header VK's node identity, as in prove-seal.
    const seal_vk = if (t) |tt| blk: {
        const hvk = try loadVk(a, tt.vk);
        var hs = try CS.sharedOfId(gpa, hvk.node);
        defer hs.deinit(gpa);
        std.debug.print("  header root: {s}'s node identity, paths of depth {d}\n", .{ tt.vk, tt.d });
        break :blk try CS.setupVkT(gpa, a, tables, ms, gen, &jshared, &sshared, &hs, tt.d, BT.circuitFri());
    } else try CS.setupVk(gpa, a, tables, ms, gen, &jshared, &sshared, BT.circuitFri());
    const pinned = try writeVk(a, .seal, try std.fmt.allocPrint(a, "{s}/seal.vk", .{out}), try seal_vk.encode(a));
    std.debug.print("seal VK remade: trace 2^{d} ({d:.1}s); {s}\n", .{ seal_vk.trace_log, secs(timer.lap()), if (pinned) "it equals the pinned one" else "it is NOT a pinned one" });
}

const SR = sb.recursion.seal_root;

/// `prove-seal-root <sealvk> <seal-<to>.bin> <out-dir>` (SEAL-ROOT, issue #2): the seal proof, accepted
/// only under its pinned VK (identity, configuration, native verification), wrapped in the root circuit
/// (`seal_root.zig`: the multiverifier over the seal, at the Cairo verifier's sizes, proved on the root
/// profile). Writes `<out>/root.proof` (the Cairo verifier's `--arguments-file`), `<out>/root_outputs.json`
/// (the root's output digest, upstream's file), `<out>/root.json` (the circuit's constants, the identities,
/// the digests and the expected Cairo output) and `<out>/rootvk.bin`. This checks the seal *proof*, not
/// its statement: `verify-seal` recomputes the seal's output digest from public data, and a consumer
/// compares the Cairo verifier's output with `cairo_output` of that digest under the pinned root VK.
/// `setup-seal-root`: the root VK only, no proof.
fn sealRoot(gpa: std.mem.Allocator, a: std.mem.Allocator, sealvk_path: []const u8, seal_path: []const u8, out: []const u8, unpinned: bool, do_prove: bool) !void {
    var timer = try std.time.Timer.start();
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const svk = try CS.Vk.decode(a, try readPinnedVk(a, .seal, sealvk_path, unpinned));
    var f = try CS.File.decode(gpa, a, try S.readFile(a, seal_path));
    defer f.proof.deinit();
    if ((svk.d != 0) != (f.hdr != null)) return error.WrongSealKind;
    if (!std.mem.eql(u32, &f.proof.circuit_hash, &svk.id.hash)) return error.WrongCircuit;
    var shared = try CS.pinnedSharedOf(gpa, &f.proof, &.{svk.id}, svk.fri, svk.trace_log);
    defer shared.deinit(gpa);
    const d = try L.verifyCircuit(gpa, tables, &f.proof);
    std.debug.print("seal proof {s}: the seal VK's circuit, verified; output digest {x} ({d:.1}s)\n", .{ seal_path, wordBytes(d), secs(timer.lap()) });
    try std.fs.cwd().makePath(out);
    const vk_out = try std.fmt.allocPrint(a, "{s}/rootvk.bin", .{out});
    if (!do_prove) {
        const vk = try SR.setup(gpa, &tables.table, svk.id, &shared);
        const pinned = try writeVk(a, .sealroot, vk_out, try vk.encode(a));
        std.debug.print("seal root VK remade: trace 2^{d}, circuit hash {x} ({d:.1}s); {s}\n", .{ vk.trace_log, wordBytes(vk.root.hash), secs(timer.lap()), if (pinned) "it equals the pinned one" else "it is NOT a pinned one" });
        return;
    }
    const p = try SR.prove(gpa, a, tables, &f.proof, svk.id, &shared);
    std.debug.print("seal root proved: {d} variables, trace 2^{d}, {d} bytes of felts ({d:.1}s)\n", .{ p.n_vars, p.vk.trace_log, p.json.len, secs(timer.lap()) });
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/root.proof", .{out}), p.json);
    var outs: std.Io.Writer.Allocating = .init(a);
    try outs.writer.writeAll("[");
    for (p.root_out, 0..) |w, i| try outs.writer.print("{s}{d}", .{ if (i == 0) "" else ",", w });
    try outs.writer.writeAll("]");
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/root_outputs.json", .{out}), outs.written());
    var consts: std.Io.Writer.Allocating = .init(a);
    try SR.writeConsts(&consts.writer, &p);
    try S.writeFileAtomic(try std.fmt.allocPrint(a, "{s}/root.json", .{out}), consts.written());
    const pinned = try writeVk(a, .sealroot, vk_out, try p.vk.encode(a));
    std.debug.print("SEAL ROOT {s}/root.proof: root circuit hash {x}{s}; expected Cairo verifier output {any}\n", .{ out, wordBytes(p.vk.root.hash), if (pinned) " (pinned)" else " (not pinned)", SR.cairoOutput(&p.vk, p.seal_out) });
}

fn pathIn(a: std.mem.Allocator, steps: []const HT.Step) !CS.PathIn {
    const sibs = try a.alloc([8]u32, steps.len);
    const sides = try a.alloc(bool, steps.len);
    for (steps, sibs, sides) |st, *x, *y| {
        x.* = st.sibling;
        y.* = st.left;
    }
    return .{ .sibs = sibs, .sides = sides };
}

/// `verify-seal <vk> <file.sbchain> <out-dir> <epoch>...`: the header chain proof, then `<out>/seal-<to>.bin`
/// against the pinned seal VK (`<out>/sealvk.bin`), with the heads opened against the chain's `T` and the
/// set facts from the passes' public final states; the chain's start set against Core's assumeUTXO anchor.
/// What a verified seal proves about the set after its last block, for `verify-snapshot`.
const SealFacts = struct { to: u32, count: u64, amount: u128, hash: [32]u8, max_height: u32, tip: ?CS.TOpen, t: ?HT.Words, n_headers: usize };

fn verifySeal(gpa: std.mem.Allocator, a: std.mem.Allocator, vk_path: []const u8, chain_path: []const u8, out: []const u8, min_work: u256, unpinned: bool, paths: ?usize, specs: []const ChainSpec) !SealFacts {
    _ = paths; // the seal VK says whether the header chain is in-circuit
    var timer = try std.time.Timer.start();
    const vk = try loadVk(a, vk_path);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    var c = try S.Chain.decode(gpa, a, try S.readFile(a, chain_path));
    defer c.deinit();
    const to = specs[specs.len - 1].to;
    const jvk = try EJ.Vk.decode(a, try readPinnedVk(a, .join, try std.fmt.allocPrint(a, "{s}/joinvk.bin", .{out}), unpinned));
    const seal_vk = try CS.Vk.decode(a, try readPinnedVk(a, .seal, try std.fmt.allocPrint(a, "{s}/sealvk.bin", .{out}), unpinned));
    // The header chain: verified natively (D-051), or only its plan and key here and its root in-circuit
    // (D-052: the seal verifies the root proof, the genesis checks and every block-hash path).
    var n_headers: usize = undefined;
    var t_words: ?HT.Words = null;
    var tv: ?CS.TVerify = null;
    if (seal_vk.d == 0) {
        const s = try S.verifyChain(gpa, a, tables, &vk, &c);
        if (min_work != 0 and s.work < min_work) return error.InsufficientWork;
        n_headers = s.headers;
        t_words = s.t;
        std.debug.print("chain proof verified: headers 0..{d} ({d:.1}s)\n", .{ s.headers - 1, secs(timer.lap()) });
    } else {
        const ex = try S.rootExpect(a, &vk, &c);
        n_headers = ex.n;
        tv = .{ .hhash = ex.hash, .hkey = ex.key };
        std.debug.print("header chain plan checked: headers 0..{d}; its root proof, genesis and block-hash paths verified in the seal ({d:.1}s)\n", .{ ex.n - 1, secs(timer.lap()) });
    }
    const path = try std.fmt.allocPrint(a, "{s}/seal-{d}.bin", .{ out, to });
    var f = try CS.File.decode(gpa, a, try S.readFile(a, path));
    defer f.proof.deinit();
    if (pinnedName(.set, f.setvk)) |nm| {
        std.debug.print("set VK in {s}: pinned ({s})\n", .{ path, nm });
    } else if (unpinned) {
        std.debug.print("set VK in {s}: NOT PINNED, accepted by --unpinned (tests only: it does not fix the circuits)\n", .{path});
    } else {
        std.debug.print("REJECTED: the set VK in {s} is not a pinned production VK (vk/epoch/; --unpinned for tests)\n", .{path});
        return error.VkNotPinned;
    }
    const svk = try ST.Vk.decode(f.setvk);
    const n = specs.len;
    const gen = specs[0].from.height == 0;
    if (f.sets.len != CS.nSets(n, gen)) return error.WrongSets;
    const ins = try a.alloc(EJ.EpochIn, n);
    for (specs, ins, 0..) |sp, *in, i| {
        if ((sp.from.height == 0) != (sp.from.prev_set == null)) return error.PrevSetRequired;
        const tvk = try a.create(BT.Vk);
        tvk.* = try BT.Vk.decode(try readPinnedVk(a, .tree, try std.fmt.allocPrint(a, "{s}/treevk.bin", .{sp.dir}), unpinned));
        const fin = SSG.finish(f.sets[CS.endIdx(gen, i)].final).digest;
        const prev: ?[32]u8 = if (CS.hasStart(gen, i)) SSG.finish(f.sets[CS.startIdx(gen, i)].final).digest else null;
        in.* = .{ .tvk = tvk, .ep = .{ .from = sp.from.height, .to = sp.to, .prev = prev, .fin = fin } };
    }
    const v = try CS.verify(gpa, a, tables, &seal_vk, &jvk, &svk, &f, ins, n_headers, t_words, tv);
    if (v.open.t) |t| {
        const work = CS.workOf(t.work);
        if (min_work != 0 and work < min_work) {
            std.debug.print("REJECTED: chainwork 0x{x} below the required minimum 0x{x}\n", .{ work, min_work });
            return error.InsufficientWork;
        }
        std.debug.print("  header chain (in the seal): tip at height {d}, chainwork 0x{x}, tip hash {x}\n", .{ t.height, work, wordBytes(t.tip) });
    }
    std.debug.print("seal verified: ONE proof for blocks {d}..{d} ({d} epochs) and their coin sets, every check in-circuit ({d:.1}s)\n", .{ v.open.a, v.open.b, n, secs(timer.lap()) });
    if (v.start_hash) |sh| for (set_anchors) |an| if (an.height + 1 == specs[0].from.height) {
        var want: [32]u8 = undefined;
        _ = try std.fmt.hexToBytes(&want, an.hash);
        if (!std.mem.eql(u8, &sh, &want)) {
            std.debug.print("REJECTED: the set after block {d} is not Core's assumeUTXO set\n", .{an.height});
            return error.AnchorMismatch;
        }
        std.debug.print("  start set after block {d}: Core's assumeUTXO hash_serialized\n", .{an.height});
    };
    std.debug.print("VERIFIED blocks {d}..{d} as one sealed proof: the coin set after block {d} is {d} coins\n", .{ v.open.a, v.open.b, to, v.open.count });
    const sd = CS.sealOut(&v.open);
    std.debug.print("  seal output digest {x}\n", .{wordBytes(sd)});
    for (pinnedOf(.sealroot)) |pr| {
        const rvk = SR.Vk.decode(pr.bytes) catch continue;
        if (!std.meta.eql(rvk.seal, seal_vk.id)) continue;
        std.debug.print("  Cairo verifier output expected for the root proof ({s}): {any}\n", .{ pr.name, SR.cairoOutput(&rvk, sd) });
    }
    std.debug.print("  total amount     {d} sat\n  highest coin at  {d}\n  Merkle root      {x}\n  hash_serialized  {x}  (Core's HASH_SERIALIZED of this set)\n", .{ v.open.amount, v.open.max_height, wordBytes(v.open.mroot), v.hash });
    return .{ .to = to, .count = v.open.count, .amount = v.open.amount, .hash = v.hash, .max_height = v.open.max_height, .tip = v.open.t, .t = t_words, .n_headers = n_headers };
}

const SNAP = sb.block.snapshot;

fn sha256d(h: *const H.Header) [32]u8 {
    var d: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(h, &d, .{});
    std.crypto.hash.sha2.Sha256.hash(&d, &d, .{});
    return d;
}

/// `verify-snapshot <utxo.dat> <headers.bin> <vk> <file.sbchain> <out-dir> <epoch>...` (NODE-BOOT): verifies
/// the seal as `verify-seal` does, then checks that a Core UTXO snapshot (`dumptxoutset`) is the proven set
/// after the seal's last block: its base block is that block of the proven header chain (with SEAL-T, the
/// headers from it to the proven tip link by hash and end at the tip; otherwise its hash is in the
/// verified `T`), and its coins, read and decompressed as Core's loader does, give the proven count, amount
/// and `hash_serialized`. The headers file is untrusted: the headers used are checked against the proof.
fn verifySnapshot(gpa: std.mem.Allocator, a: std.mem.Allocator, snap_path: []const u8, headers_path: []const u8, vk_path: []const u8, chain_path: []const u8, out: []const u8, min_work: u256, unpinned: bool, specs: []const ChainSpec) !void {
    const meta = try SNAP.readMetaFile(snap_path);
    var base_disp = meta.base;
    std.mem.reverse(u8, &base_disp);
    std.debug.print("snapshot {s}: base block {x}, {d} coins announced\n", .{ snap_path, base_disp, meta.count });
    if (!std.mem.eql(u8, &meta.network, &SNAP.mainnet_magic)) {
        if (!unpinned) {
            std.debug.print("REJECTED: the snapshot is not for mainnet (network magic {x}; --unpinned for tests)\n", .{meta.network});
            return error.WrongNetwork;
        }
        std.debug.print("network magic {x}: NOT mainnet, accepted by --unpinned (tests only)\n", .{meta.network});
    }
    const f = try verifySeal(gpa, a, vk_path, chain_path, out, min_work, unpinned, null, specs);
    // The base block: block `to` of the proven chain.
    const all = try loadHeaderFile(a, headers_path);
    if (all.len <= f.to) return error.HeadersTooShort;
    const base = sha256d(&all[f.to]);
    if (f.tip) |t| {
        if (all.len <= t.height) return error.HeadersTooShort;
        var h: usize = t.height;
        while (h > f.to) : (h -= 1) if (!std.mem.eql(u8, all[h][4..36], &sha256d(&all[h - 1]))) return error.HeadersNotLinked;
        if (!std.meta.eql(HT.blockHash(&all[t.height]), t.tip)) {
            std.debug.print("REJECTED: header {d} of {s} is not the proven tip\n", .{ t.height, headers_path });
            return error.TipMismatch;
        }
        std.debug.print("block {d}: an ancestor of the proven tip (height {d}) by hash links\n", .{ f.to, t.height });
    } else if (f.t) |tw| {
        if (all.len < f.n_headers) return error.HeadersTooShort;
        const hashes = try a.alloc(HT.Words, f.n_headers);
        for (hashes, all[0..f.n_headers]) |*x, *hd| x.* = HT.blockHash(hd);
        const steps = try HT.inclusionProof(a, hashes, f.to);
        if (!try HT.verifyAt(a, hashes[f.to], steps, f.to, f.n_headers, tw)) return error.InclusionFailed;
        std.debug.print("block {d}: included in the verified chain's T\n", .{f.to});
    } else return error.NoHeaderBinding;
    if (!std.mem.eql(u8, &base, &meta.base)) {
        std.debug.print("REJECTED: the snapshot's base block is not block {d} of the proven chain\n", .{f.to});
        return error.BaseMismatch;
    }
    var timer = try std.time.Timer.start();
    const got = try SNAP.scan(gpa, snap_path, f.to);
    std.debug.print("snapshot read: {d} coins, {d} sat, highest coin at {d}, hash_serialized {x} ({d:.1}s)\n", .{ got.count, got.amount, got.max_height, got.hash, secs(timer.lap()) });
    var ok = true;
    if (got.count != f.count) {
        std.debug.print("MISMATCH: coin count {d}, proven {d}\n", .{ got.count, f.count });
        ok = false;
    }
    if (got.amount != f.amount) {
        std.debug.print("MISMATCH: amount {d} sat, proven {d}\n", .{ got.amount, f.amount });
        ok = false;
    }
    if (got.max_height != f.max_height) {
        std.debug.print("MISMATCH: highest coin {d}, proven {d}\n", .{ got.max_height, f.max_height });
        ok = false;
    }
    if (!std.mem.eql(u8, &got.hash, &f.hash)) {
        std.debug.print("MISMATCH: hash_serialized {x}, proven {x}\n", .{ got.hash, f.hash });
        ok = false;
    }
    if (!ok) {
        std.debug.print("REJECTED: the snapshot is not the proven set after block {d}\n", .{f.to});
        return error.SnapshotMismatch;
    }
    std.debug.print("VERIFIED: {s} is the proven coin set after block {d} ({x}); load it with `bitcoin-cli loadtxoutset` on a node that accepts this base block\n", .{ snap_path, f.to, base_disp });
}

/// `set-to-snapshot <set.bin> <headers.bin> <height> <out.dat> [--network <hex>]`: writes a set file as a
/// Core UTXO snapshot after block `height` (scripts stored raw, which Core's loader accepts), for tests
/// of `verify-snapshot` on chains Core cannot dump (the test chain).
fn setToSnapshot(gpa: std.mem.Allocator, a: std.mem.Allocator, set_path: []const u8, headers_path: []const u8, height: u32, out_path: []const u8, network: [4]u8) !void {
    const all = try loadHeaderFile(a, headers_path);
    if (all.len <= height) return error.HeadersTooShort;
    var rd: sb.block.set_file.Reader = undefined;
    try rd.init(gpa, set_path);
    defer rd.deinit();
    var coins: std.ArrayListUnmanaged(SNAP.TestCoin) = .empty;
    while (try rd.next()) |c| try coins.append(a, .{ .txid = c.txid, .vout = c.vout, .height = c.height, .cb = c.cb, .ser = try a.dupe(u8, c.txout()) });
    const bytes = try SNAP.encode(a, network, sha256d(&all[height]), coins.items);
    try std.fs.cwd().writeFile(.{ .sub_path = out_path, .data = bytes });
    std.debug.print("wrote {s}: {d} coins after block {d}, {d} bytes\n", .{ out_path, coins.items.len, height, bytes.len });
}

/// An outpoint `<txid>:<vout>` (txid in display order, as Core prints it) as a set key: the txid's
/// internal bytes, then `vout` big-endian.
fn parseOutpoint(s: []const u8) ![36]u8 {
    const c = std.mem.indexOfScalar(u8, s, ':') orelse return error.BadOutpoint;
    if (c != 64) return error.BadOutpoint;
    var k: [36]u8 = undefined;
    _ = try std.fmt.hexToBytes(k[0..32], s[0..64]);
    std.mem.reverse(u8, k[0..32]);
    std.mem.writeInt(u32, k[32..36], try std.fmt.parseInt(u32, s[c + 1 ..], 10), .big);
    return k;
}

fn printOutpoint(k: [36]u8) void {
    var t = k[0..32].*;
    std.mem.reverse(u8, &t);
    std.debug.print("{x}:{d}", .{ t, std.mem.readInt(u32, k[32..36], .big) });
}

/// `set-member <set.bin> <work-dir> <out> <txid>:<vout>...`: the membership (or non-membership) proofs
/// of outpoints in the set the pass at `<work-dir>` proves (its segments' logs), checked against the
/// pass's root, in one file.
fn setMember(gpa: std.mem.Allocator, a: std.mem.Allocator, set_path: []const u8, work: []const u8, out: []const u8, ops: []const []const u8) !void {
    const keys = try a.alloc([36]u8, ops.len);
    for (keys, ops) |*k, op| k.* = try parseOutpoint(op);
    const seg0 = try ST.decodeSeg(a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/seg/0.sbseg", .{work})));
    // Mapped, not read: a set file (~14 GB) can be as large as a small host's memory.
    const fd = try std.fs.cwd().openFile(set_path, .{});
    defer fd.close();
    const size = try fd.getEndPos();
    if (size == 0) return error.EmptySet;
    const file = try std.posix.mmap(null, size, std.posix.PROT.READ, .{ .TYPE = .PRIVATE }, fd.handle, 0);
    defer std.posix.munmap(file);
    const ms = try ST.proveMembers(a, file, seg0.logs, keys);
    var p = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{work})));
    defer p.root.proof.deinit();
    const f = try ST.factsOf(&p);
    for (ms) |*m| {
        try ST.verifyMember(m, f.root, f.last);
        std.debug.print("{s} proof for ", .{if (m.present) "membership" else "non-membership"});
        printOutpoint(m.key);
        std.debug.print(": path {d}\n", .{m.path.len});
    }
    const bytes = try ST.encodeMembers(a, ms);
    try S.writeFileAtomic(out, bytes);
    std.debug.print("{d} proofs written to {s} ({d} bytes)\n", .{ ms.len, out, bytes.len });
}

/// The segment index of the set `file` at `path` (`passSegments` on a miss, ~5 min for mainnet, then
/// written there); its roots must fold to the pass's `root`.
fn loadSegIndex(a: std.mem.Allocator, file: []const u8, logs: ST.Logs, path: []const u8, root: [8]u32) !ST.SegIndex {
    var timer = try std.time.Timer.start();
    const ix: ST.SegIndex = if (fileExists(path)) try ST.SegIndex.decode(a, try S.readFile(a, path)) else blk: {
        std.debug.print("building the segment index (once)…\n", .{});
        const ps = try ST.passSegments(a, file, logs);
        const half: u32 = @as(u32, 1) << @intCast(logs[SSG.C.rec] - 1);
        const ends = try a.alloc(u64, ps.ends.len);
        for (ends, ps.ends) |*e, x| e.* = x;
        const ix: ST.SegIndex = .{ .half = half, .ends = ends, .roots = ps.roots, .lasts = ps.lasts };
        try S.writeFileAtomic(path, try ix.encode(a));
        break :blk ix;
    };
    if (!std.mem.eql(u32, &ix.root(), &root)) return error.IndexRootMismatch;
    if (ix.ends[ix.ends.len - 1] != file.len) return error.IndexSizeMismatch;
    std.debug.print("segment index {s}: {d} segments, HALF {d}, root {x} = the pass's root ({d:.1}s)\n", .{ path, ix.ends.len, ix.half, wordBytes(root), secs(timer.lap()) });
    return ix;
}

/// `set-index <set.bin> <work-dir> <out>`: the set's segment index (WEB-MEMBER) for the website, which
/// fetches it and then one segment of `<set.bin>` by byte range; checked against the pass's root.
fn setIndex(gpa: std.mem.Allocator, a: std.mem.Allocator, set_path: []const u8, work: []const u8, out: []const u8) !void {
    const seg0 = try ST.decodeSeg(a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/seg/0.sbseg", .{work})));
    const fd = try std.fs.cwd().openFile(set_path, .{});
    defer fd.close();
    const size = try fd.getEndPos();
    if (size == 0) return error.EmptySet;
    const file = try std.posix.mmap(null, size, std.posix.PROT.READ, .{ .TYPE = .PRIVATE }, fd.handle, 0);
    defer std.posix.munmap(file);
    var p = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{work})));
    defer p.root.proof.deinit();
    _ = try loadSegIndex(a, file, seg0.logs, out, (try ST.factsOf(&p)).root);
}

/// The most outpoints one `serve-member` query may ask for.
const max_query = 16;

/// `serve-member <set.bin> <work-dir> <port> [--bind <ip>]` (WEB-MEMBER): an HTTP server for the website.
/// `GET /member?op=<txid>:<vout>[,…]` answers an `.sbmember` file (the same bytes `set-member` writes)
/// with the outpoints' membership or non-membership proofs; the browser checks them against the root
/// of a seal it verified itself, so this server is not trusted. The segment index (`passSegments`, ~5
/// min once) is cached as `<work-dir>/segindex.bin`; at start its root must equal the pass's root.
fn serveMember(gpa: std.mem.Allocator, a: std.mem.Allocator, set_path: []const u8, work: []const u8, port: u16, bind: []const u8) !void {
    const seg0 = try ST.decodeSeg(a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/seg/0.sbseg", .{work})));
    const fd = try std.fs.cwd().openFile(set_path, .{});
    defer fd.close();
    const size = try fd.getEndPos();
    if (size == 0) return error.EmptySet;
    const file = try std.posix.mmap(null, size, std.posix.PROT.READ, .{ .TYPE = .PRIVATE }, fd.handle, 0);
    defer std.posix.munmap(file);
    var p = try ST.decodePass(gpa, a, try S.readFile(a, try std.fmt.allocPrint(a, "{s}/pass.bin", .{work})));
    defer p.root.proof.deinit();
    const facts = try ST.factsOf(&p);
    const ix = try loadSegIndex(a, file, seg0.logs, try std.fmt.allocPrint(a, "{s}/segindex.bin", .{work}), facts.root);

    const addr = try std.net.Address.parseIp(bind, port);
    var server = try addr.listen(.{ .reuse_address = true });
    defer server.deinit();
    std.debug.print("serving membership proofs on http://{s}:{d}/member?op=<txid>:<vout>\n", .{ bind, port });
    while (true) {
        const conn = server.accept() catch continue;
        defer conn.stream.close();
        handleMember(gpa, conn, file, ix, facts) catch |e| std.debug.print("request failed: {s}\n", .{@errorName(e)});
    }
}

fn handleMember(gpa: std.mem.Allocator, conn: std.net.Server.Connection, file: []const u8, ix: ST.SegIndex, facts: ST.Facts) !void {
    var rbuf: [8192]u8 = undefined;
    var wbuf: [8192]u8 = undefined;
    var cr = conn.stream.reader(&rbuf);
    var cw = conn.stream.writer(&wbuf);
    var http = std.http.Server.init(cr.interface(), &cw.interface);
    var req = try http.receiveHead();
    const cors: []const std.http.Header = &.{
        .{ .name = "access-control-allow-origin", .value = "*" },
        .{ .name = "cache-control", .value = "no-store" },
    };
    const target = req.head.target;
    if (req.head.method == .OPTIONS) return req.respond("", .{ .status = .no_content, .keep_alive = false, .extra_headers = cors });
    if (std.mem.eql(u8, target, "/health")) return req.respond("ok\n", .{ .keep_alive = false, .extra_headers = cors });
    const prefix = "/member?op=";
    if (!std.mem.startsWith(u8, target, prefix)) return req.respond("not found\n", .{ .status = .not_found, .keep_alive = false, .extra_headers = cors });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var keys: std.ArrayList([36]u8) = .empty;
    var it = std.mem.splitScalar(u8, target[prefix.len..], ',');
    while (it.next()) |op| {
        // `%3A` for `:` from a URL-encoding client.
        const clean = try std.mem.replaceOwned(u8, a, op, "%3A", ":");
        const k = parseOutpoint(clean) catch return req.respond("bad outpoint: use <txid>:<vout>\n", .{ .status = .bad_request, .keep_alive = false, .extra_headers = cors });
        if (keys.items.len == max_query) return req.respond("too many outpoints\n", .{ .status = .bad_request, .keep_alive = false, .extra_headers = cors });
        try keys.append(a, k);
    }
    var timer = try std.time.Timer.start();
    const ms = try a.alloc(ST.Member, keys.items.len);
    for (ms, keys.items) |*m, k| {
        m.* = try ST.proveMemberIx(a, file, ix, k);
        try ST.verifyMember(m, facts.root, facts.last);
    }
    const bytes = try ST.encodeMembers(a, ms);
    std.debug.print("{d} outpoint(s): {d} bytes ({d:.0} ms)\n", .{ ms.len, bytes.len, @as(f64, @floatFromInt(timer.read())) / 1e6 });
    const hdrs: []const std.http.Header = &.{
        cors[0],                                                          cors[1],
        .{ .name = "content-type", .value = "application/octet-stream" },
    };
    return req.respond(bytes, .{ .keep_alive = false, .extra_headers = hdrs });
}

/// `verify-member <work-dir> <epoch> <file>... [--witness-script <hex>]`: verifies the set pass at
/// `<work-dir>` under the epoch's challenge once, then every membership proof in the files against its
/// root (and last key), and totals the unspent coins (an outpoint twice is rejected). With
/// `--witness-script`, every unspent coin must pay to its P2WSH scriptPubKey (`OP_0 sha256(script)`).
fn verifyMemberCmd(gpa: std.mem.Allocator, a: std.mem.Allocator, work: []const u8, sp: ChainSpec, paths: []const []const u8, unpinned: bool, witness_script: ?[]const u8) !void {
    const ms = try readMembers(a, paths, witness_script);
    const ch = try epochChallenge(gpa, a, sp);
    const tables = try L.Tables.init(gpa);
    defer tables.deinit(gpa);
    const f = try openPass(gpa, a, tables, work, ch, unpinned);
    std.debug.print("VERIFIED set pass: the set after block {d} ({d} coins)\n", .{ sp.to, f.count });
    try checkMembers(ms, f, witness_script);
}

/// The membership proofs of `paths` (an outpoint twice is rejected); prints the witness script.
fn readMembers(a: std.mem.Allocator, paths: []const []const u8, witness_script: ?[]const u8) ![]const ST.Member {
    var ms: std.ArrayList(ST.Member) = .empty;
    for (paths) |path| try ms.appendSlice(a, try ST.decodeMembers(a, try S.readFile(a, path)));
    var seen = std.AutoHashMap([36]u8, void).init(a);
    for (ms.items) |m| if (try seen.fetchPut(m.key, {})) |_| {
        std.debug.print("REJECTED: outpoint given twice: ", .{});
        printOutpoint(m.key);
        std.debug.print("\n", .{});
        return error.DuplicateOutpoint;
    };
    if (witness_script) |ws| {
        std.debug.print("witness script ({d} bytes): P2WSH scriptPubKey {x}\n", .{ ws.len, &ST.p2wsh(ws) });
        if (try ST.multisigOf(a, ws)) |msig| {
            std.debug.print("  {d}-of-{d} OP_CHECKMULTISIG over\n", .{ msig.m, msig.keys.len });
            for (msig.keys) |k| std.debug.print("    {x}\n", .{k});
        } else std.debug.print("  (not a bare m-of-n multisig script)\n", .{});
    }
    return ms.items;
}

/// Checks membership proofs against a verified pass's root (and last key) and totals the unspent
/// coins; with a witness script, each must pay to its P2WSH.
fn checkMembers(ms: []const ST.Member, f: ST.Facts, witness_script: ?[]const u8) !void {
    const spk: ?[34]u8 = if (witness_script) |ws| ST.p2wsh(ws) else null;
    var total: u64 = 0;
    var n_present: usize = 0;
    for (ms) |*m| {
        ST.verifyMember(m, f.root, f.last) catch |e| {
            std.debug.print("REJECTED: {s} for ", .{@errorName(e)});
            printOutpoint(m.key);
            std.debug.print("\n", .{});
            return e;
        };
        std.debug.print("  ", .{});
        printOutpoint(m.key);
        if (!m.present) {
            std.debug.print(" is not in the set\n", .{});
            continue;
        }
        const o = try ST.recordOutput(m.record);
        if (spk) |want| if (!std.mem.eql(u8, o.script, &want)) {
            std.debug.print(" pays to {x}, not the witness script's P2WSH\nREJECTED\n", .{o.script});
            return error.WrongScript;
        };
        const h = std.mem.readInt(u32, m.record[36..40], .little);
        std.debug.print(" is unspent: {d} sat, created at height {d}{s}", .{ o.amount, h, if (m.record[40] == 1) " (coinbase)" else "" });
        if (spk == null) std.debug.print(", scriptPubKey {x}", .{o.script});
        std.debug.print("\n", .{});
        total += o.amount;
        n_present += 1;
    }
    std.debug.print("VERIFIED {d} proofs: {d} unspent coins, {d} sat{s}\n", .{ ms.len, n_present, total, if (spk != null) " under the witness script" else "" });
}

/// `set-cut`: the segments a set file cuts into at `logs` (`set_seg.cut`, streamed coin by coin).
fn setCut(gpa: std.mem.Allocator, path: []const u8, logs: ST.Logs) !void {
    var timer = try std.time.Timer.start();
    var rd: SF.Reader = undefined;
    try rd.init(gpa, path);
    defer rd.deinit();
    var segs: u64 = 0;
    var coins: u64 = 0;
    var seg_len: usize = 0;
    var n: usize = 0;
    var ser: usize = 0;
    var lb: usize = 0;
    var min_recs: usize = std.math.maxInt(usize);
    while (try rd.next()) |c| {
        const l = c.ser.len;
        const need = SSG.minLogs(seg_len + SSG.HEAD + l, n + 1, ser + l, 64, 63, lb + SSG.leafBlocks(l));
        var fits = true;
        for (need, logs) |x, y| if (x > y) {
            fits = false;
        };
        if (!fits) {
            if (n == 0) return error.RecordTooLarge;
            segs += 1;
            min_recs = @min(min_recs, n);
            seg_len = 0;
            n = 0;
            ser = 0;
            lb = 0;
        }
        seg_len += SSG.HEAD + l;
        n += 1;
        ser += l;
        lb += SSG.leafBlocks(l);
        coins += 1;
    }
    if (n > 0) segs += 1;
    std.debug.print("{s}: {d} coins in {d} segments at logs {any} (~{d} coins each, fewest {d}; {d:.1}s)\n", .{ path, coins, segs, logs, coins / @max(segs, 1), min_recs, secs(timer.lap()) });
}
