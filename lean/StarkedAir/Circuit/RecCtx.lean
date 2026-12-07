/-
**The recursion's guarantee reaches the connect rules** (CONNECT-RULES, step 6 of the plan's "carry").

`Block.epoch_systems_coreS` (`Block/SigEpoch.lean`: BIP68 by height and by time, the full sigop cost) asks
two things of each block beyond `epoch_systems_core`: public input 5 is the height's CSV bit, and the
context component has at least `2^8` rows. Until now the recursion's composed statement
(`RecCR.forest_epochVW`) delivered `epoch_systems_core`'s hypotheses only.

- `CtxOk p`: the block leaf's height-derived context (`BlockCtx.ctx_sound`): the BIP34, CSV and segwit
  bits and the subsidy's limbs are the height's. `ctxOk_of_ctx`: the leaf's context program gives it.
- `BlockPubOkC p`: `BlockPubOk' p` and `CtxOk p`: what a block leaf proves, with its context.
- `MtpOk inst p`: `block_mtp`'s conclusion for the block `inst` holds (ANC-PRE-CSV: from height 11 the
  previous median time past, public inputs 3 and 7, is the median of 11 hash-chained predecessors).
- `epoch_hyps_of_rngC`: a proven range of such blocks gives every block hypothesis of
  `epoch_systems_coreS`, and `MtpOk` of every block.
- `forest_epochCW`: the same from the recursion's trust statement, with leaves guaranteeing
  `LeafAt BlockPubOkC` (or a named Blake2s collision).

The seal (`ChainSealCompose.seal_soundW`) is stated for any per-block statement `ok`; it holds at
`ok := BlockPubOkC` unchanged.
-/
import StarkedAir.Circuit.RecCR
import StarkedAir.Circuit.BlockCtx
import StarkedAir.Block.SigEpoch
import StarkedAir.Circuit.EpochChainW

namespace StarkedAir.Block

open StarkedAir
open StarkedAir.Spec.QM31 (QM)

/-- **The leaf's height-derived context**: public inputs 4, 5, 6 are the BIP34, CSV and segwit bits of
the height (input 2), and inputs 159, 160 the limbs of its subsidy. -/
def CtxOk (p : ℕ → F) : Prop :=
  ∀ H : ℕ, H < 2 ^ 30 → p 2 = (H : F) →
    p 4 = (if Spec.Block.BIP34_HEIGHT ≤ H then 1 else 0) ∧ p 5 = (if Spec.Block.CSV_HEIGHT ≤ H then 1 else 0) ∧
    p 6 = (if Spec.Block.SEGWIT_HEIGHT ≤ H then 1 else 0) ∧
    p Coin.PUB_SUBL = ((Circuit.BlockCtx.subsidy H % 2 ^ 24 : ℕ) : F) ∧
    p Coin.PUB_SUBH = ((Circuit.BlockCtx.subsidy H / 2 ^ 24 : ℕ) : F)

/-- **The leaf's context program gives `CtxOk`** (`BlockCtx.ctx_sound`): its six inputs are public inputs
2, 4, 5, 6, 159 and 160 (`block_leaf.leafCtx`). -/
theorem ctxOk_of_ctx {ρ : ℕ → Circuit.Q} {p : ℕ → F} (h : Circuit.Holds ρ Circuit.BlockCtx.ctxOps)
    (h0 : ρ 0 = ⟨p 2, 0, 0, 0⟩) (hb : ∀ j < 4, 1 ≤ j → Circuit.Q.IsBase (ρ j))
    (h1 : (ρ 1).a = p 4) (h2 : (ρ 2).a = p 5) (h3 : (ρ 3).a = p 6)
    (h4 : (ρ 4).a = p Coin.PUB_SUBL) (h5 : (ρ 5).a = p Coin.PUB_SUBH) : CtxOk p := by
  intro H hH hp
  obtain ⟨a, b, c, d, e⟩ := Circuit.BlockCtx.ctx_sound h hH (by rw [h0, hp]) hb
  exact ⟨h1 ▸ a, h2 ▸ b, h3 ▸ c, h4 ▸ d, h5 ▸ e⟩

/-- **What a block leaf proves, with its context**: the block system (`BlockPubOk'`) and the
height-derived context. -/
def BlockPubOkC (p : ℕ → F) : Prop := BlockPubOk' p ∧ CtxOk p

theorem BlockPubOkC.toV {p : ℕ → F} (h : BlockPubOkC p) : BlockPubOk' p := h.1

/-- **The previous median time past of block `inst`** (`block_mtp`'s conclusion): at heights 0–10 its
public limbs are 0; from height 11 it is the median of the times of 11 headers hash-chained, in order, to
the block's header. -/
def MtpOk (inst : ℕ → Inst) (p : ℕ → F) : Prop :=
  ((p Anc.PUB_H).val < Anc.NANC ∧ p Anc.PUB_MLO = 0 ∧ p Anc.PUB_MHI = 0) ∨
  (Anc.NANC ≤ (p Anc.PUB_H).val ∧ ∃ (b : Spec.Block.Blk) (hw : ℕ → ℕ → Spec.Sha256.Word),
    Spec.Block.parseBlock (Rb inst p) = some b ∧
    Spec.Block.stateBytes (Spec.Bitcoin.sha256d (hw Anc.NANC)) = Spec.Block.sha256d b.header ∧
    (∀ j, 1 ≤ j → j ≤ Anc.NANC → Spec.Bitcoin.prevHash (hw j) = Spec.Bitcoin.sha256d (hw (j - 1))) ∧
    (p Anc.PUB_MLO).val < 65536 ∧ (p Anc.PUB_MHI).val < 65536 ∧
    Anc.mtpOf p = Spec.Bitcoin.medianTimePast
      ((List.range Anc.NANC).map (fun k => Spec.Bitcoin.timeOf (hw k))).reverse)

/-- Anchor the AIR's predecessor window in the header chain. The SHA256d hypothesis is local to
the compared 80-byte headers, and equality only concerns their 20 words. -/
theorem MtpOk.onChain {inst : ℕ → Inst} {p : ℕ → F} (h : MtpOk inst p)
    {hs : ℕ → ℕ → Spec.Sha256.Word} {height : ℕ} (hh : (p Anc.PUB_H).val = height)
    (hlink : ∀ j, 1 ≤ j → j ≤ height → Spec.Bitcoin.prevHash (hs j) = Spec.Bitcoin.sha256d (hs (j - 1)))
    (hblock : ∀ b, Spec.Block.parseBlock (Rb inst p) = some b →
      Spec.Block.sha256d b.header = Spec.Block.stateBytes (Spec.Bitcoin.sha256d (hs height)))
    (hsha : ∀ j ≤ height, ∀ a, Spec.Block.stateBytes (Spec.Bitcoin.sha256d a) =
      Spec.Block.stateBytes (Spec.Bitcoin.sha256d (hs j)) → ∀ w < 20, a w = hs j w) :
    Anc.mtpOf p = if height < Anc.NANC then 0 else Spec.Bitcoin.medianTimePast
      ((List.range Anc.NANC).map (fun k => Spec.Bitcoin.timeOf (hs (height - Anc.NANC + k)))).reverse := by
  rcases h with ⟨hl, hm, hn⟩ | ⟨hl, b, hw, hp, he, hprev, -, -, hmed⟩
  · rw [if_pos (hh ▸ hl), Anc.mtpOf, hm, hn]
    rfl
  · have hlo : Anc.NANC ≤ height := hh ▸ hl
    rw [if_neg (Nat.not_lt.mpr hlo), hmed]
    have same : ∀ k ≤ Anc.NANC, ∀ w < 20,
        hw (Anc.NANC - k) w = hs (height - k) w := by
      intro k
      induction k with
      | zero =>
        intro _ w hw'
        exact hsha height (le_refl _) _ (he.trans (hblock b hp)) w hw'
      | succ k ih =>
        intro hk w hw'
        have hka : 1 ≤ Anc.NANC - k := by omega
        have hkh : 1 ≤ height - k := by omega
        have ep : Spec.Bitcoin.prevHash (hw (Anc.NANC - k)) =
            Spec.Bitcoin.prevHash (hs (height - k)) := by
          unfold Spec.Bitcoin.prevHash
          rw [ih (by omega) 1 (by decide), ih (by omega) 2 (by decide), ih (by omega) 3 (by decide),
            ih (by omega) 4 (by decide), ih (by omega) 5 (by decide), ih (by omega) 6 (by decide),
            ih (by omega) 7 (by decide), ih (by omega) 8 (by decide)]
        rw [hprev _ hka (by omega), hlink _ hkh (by omega)] at ep
        rw [show Anc.NANC - (k + 1) = Anc.NANC - k - 1 by omega,
          show height - (k + 1) = height - k - 1 by omega]
        exact hsha _ (by omega) _ (congrArg Spec.Block.stateBytes ep) w hw'
    congr 2
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have e := same (Anc.NANC - j) (by omega) 17 (by decide)
    rw [show Anc.NANC - (Anc.NANC - j) = j by omega,
      show height - (Anc.NANC - j) = height - Anc.NANC + j by omega] at e
    unfold Spec.Bitcoin.timeOf
    rw [e]

/-- The public hash used by the block tree also anchors the ancestry AIR's last header. -/
theorem block_mtp_onChain {p : ℕ → F} (h : BlockPubOk' p)
    {hs : ℕ → ℕ → Spec.Sha256.Word} {height : ℕ} (hh : (p Anc.PUB_H).val = height)
    (hlink : ∀ j, 1 ≤ j → j ≤ height → Spec.Bitcoin.prevHash (hs j) = Spec.Bitcoin.sha256d (hs (j - 1)))
    (hhash : Circuit.BlockTree.hashOf p = Spec.Bitcoin.sha256d (hs height))
    (hsha : ∀ j ≤ height, ∀ a, Spec.Block.stateBytes (Spec.Bitcoin.sha256d a) =
      Spec.Block.stateBytes (Spec.Bitcoin.sha256d (hs j)) → ∀ w < 20, a w = hs j w) :
    Anc.mtpOf p = if height < Anc.NANC then 0 else Spec.Bitcoin.medianTimePast
      ((List.range Anc.NANC).map (fun k => Spec.Bitcoin.timeOf (hs (height - Anc.NANC + k)))).reverse := by
  obtain ⟨inst, L, hL, -, -, h8, hsize, hsat, -⟩ := h
  have hL' : ∀ i < 15, (inst i).logSize = L i := fun i hi => hL i (by omega)
  have hhashSat := (blockSys_sat hsat).1
  obtain ⟨b, hb, H, he, hlam⟩ := hash_pub hL' hhashSat hsize
  have hlimb : ∀ j < 16, p (25 + j) = (HeaderTree.limbsOf H).getD j 0 := by
    intro j hj
    rw [HeaderTree.limbsOf_get hj]
    exact hlam j hj
  have h16 : ∀ j < 16, (p (25 + j)).val < 65536 := by
    intro j hj
    rw [hlimb j hj, HeaderTree.limbsOf_get hj, ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact StarkedAir.Sha256.half16_lt _ _
    · exact Fields.lt_P (by have := StarkedAir.Sha256.half16_lt (Spec.HeaderTree.stWord H (j / 2)) (j % 2); omega)
  have heq : Circuit.BlockTree.hashOf p = H := by
    apply HeaderTree.limbsOf_inj
    exact (Circuit.BlockTree.limbs_ext (fun j hj => (Circuit.BlockTree.limbsOf_stateAt h16 j hj).symm)).symm.trans
      (Circuit.BlockTree.limbs_ext hlimb)
  apply MtpOk.onChain (block_mtp hL hsat hsize h8) hh hlink _ hsha
  intro b' hb'
  change Spec.Block.parseBlock (Rb inst p) = some b at hb
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  rw [← hhash, heq, he]

/-- **The root, with the context.** A proven nonempty range of blocks with their context, below height
`2^30`, gives every block hypothesis of `epoch_systems_coreS`: those of `epoch_systems_core`
(`epoch_hyps_of_rng'`), each context component of at least `2^8` rows, and public input 5 the height's
CSV bit; and each block's previous median time past is proven (`MtpOk`). -/
theorem epoch_hyps_of_rngC {r : Rng} {ok : (ℕ → F) → Prop} (hr : RngOkP ok r)
    (base : ∀ p, ok p → BlockPubOkC p) (hn : 0 < r.n) (hh : r.lo + r.n ≤ 2 ^ 30) :
    ∃ (pub : ℕ → ℕ → F) (inst : ℕ → ℕ → Inst) (L : ℕ → ℕ → ℕ) (_ : ∀ i, Setup (inst i) (pub i) (L i 1)),
      (∀ i < r.n, ∀ c < 15, (inst i c).logSize = L i c) ∧ (∀ i < r.n, hashSys.SatisfiedExt (inst i) (pub i) []) ∧
      (∀ i < r.n, SizeOk (L i)) ∧ (∀ i < r.n, 8 ≤ L i 7) ∧ (∀ i < r.n, pub i 2 = ((r.lo + i : ℕ) : F)) ∧
      (∀ i < r.n, pub i 5 = if Spec.Block.CSV_HEIGHT ≤ r.lo + i then 1 else 0) ∧
      (∀ i < r.n, pub i Coin.PUB_LOST = if Spec.Coins.bip30Lost (r.lo + i) then 1 else 0) ∧
      (∀ i < r.n, FpWalk.gQ (pub i) = r.γ) ∧ (∀ i < r.n, RunSum.pQ (pub i) Coin.PUB_Z = r.z) ∧
      (∀ i < r.n, ∀ k < Coin.W, RunSum.pQ (pub i) (Coin.PUB_ALPHA k) = r.α ^ k) ∧
      ∑ i ∈ Finset.range r.n, RunSum.pQ (pub i) Coin.PUB_S = r.s ∧
      (∀ i < r.n, MtpOk (inst i) (pub i)) ∧ (∀ i < r.n, ok (pub i)) := by
  obtain ⟨P, hP, hs, -⟩ := hr
  -- Beyond the range, repeat the last block (the epoch theorem wants a setup at every index).
  let idx : ℕ → ℕ := fun i => if i < r.n then i else r.n - 1
  have hidx : ∀ i, idx i < r.n := fun i => by simp only [idx]; split <;> omega
  have hok : ∀ i, BlockPubOk' (P (idx i)) := fun i => (base _ (hP _ (hidx i)).1).1
  let inst : ℕ → ℕ → Inst := fun i => Classical.choose (hok i)
  let L : ℕ → ℕ → ℕ := fun i => Classical.choose (Classical.choose_spec (hok i))
  have hspec' : ∀ i, (∀ c < 16, (inst i c).logSize = L i c) ∧ 8 ≤ L i 7 ∧ 8 ≤ L i 11 ∧ 8 ≤ L i 15 ∧
      SizeOk (L i) ∧ blockSys.SatisfiedExt (inst i) (P (idx i)) [] ∧
      Nonempty (Setup (inst i) (P (idx i)) (L i 1)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hok i))
  have hspec : ∀ i, (∀ c < 15, (inst i c).logSize = L i c) ∧ SizeOk (L i) ∧
      hashSys.SatisfiedExt (inst i) (P (idx i)) [] ∧ Nonempty (Setup (inst i) (P (idx i)) (L i 1)) := fun i =>
    ⟨fun c hc => (hspec' i).1 c (by omega), (hspec' i).2.2.2.2.1,
      (blockSys_sat (hspec' i).2.2.2.2.2.1).1, (hspec' i).2.2.2.2.2.2⟩
  have hid : ∀ i < r.n, idx i = i := fun i hi => by simp only [idx]; rw [if_pos hi]
  refine ⟨fun i => P (idx i), inst, L, fun i => Classical.choice (hspec i).2.2.2, fun i _ => (hspec i).1,
    fun i _ => (hspec i).2.2.1, fun i _ => (hspec i).2.1, fun i _ => (hspec' i).2.1, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i _ => ?_, fun i _ => (hP _ (hidx i)).1⟩
  · simp only [hid i hi]; exact (hP i hi).2.1
  · simp only [hid i hi]
    exact ((base _ (hP i hi).1).2 (r.lo + i) (by omega) (hP i hi).2.1).2.1
  · simp only [hid i hi]; exact (hP i hi).2.2.1
  · simp only [hid i hi]; exact (hP i hi).2.2.2.1
  · simp only [hid i hi]; exact (hP i hi).2.2.2.2.1
  · simp only [hid i hi]; exact (hP i hi).2.2.2.2.2
  · rw [hs]; exact Finset.sum_congr rfl fun i hi => by simp only [hid i (Finset.mem_range.mp hi)]
  · exact block_mtp (hspec' i).1 (hspec' i).2.2.2.2.2.1 (hspec' i).2.2.2.2.1 (hspec' i).2.2.2.1

/-- A recursively proven range gives the epoch's connect rules with the same challenge and partial sum. -/
theorem epoch_core_of_rngFor {r : Rng} {ok : (ℕ → F) → Prop} (hr : RngOkP ok r)
    (base : ∀ p, ok p → BlockPubOkC p) (hn : 0 < r.n)
    (hh : r.lo + r.n ≤ 2 ^ 23) :
    ∃ (pub : ℕ → ℕ → F) (inst : ℕ → ℕ → Inst) (txs : ℕ → List Spec.Block.Tx),
      (∀ i < r.n, (Spec.Block.parseBlock (Rb (inst i) (pub i))).map (·.txs) = some (txs i)) ∧
      (∀ i < r.n, (pub i Anc.PUB_H).val = r.lo + i ∧ MtpOk (inst i) (pub i)) ∧
      (∑ i ∈ Finset.range r.n, RunSum.pQ (pub i) Coin.PUB_S = r.s) ∧
      EpochCoreRules r.n r.lo pub txs r.γ r.α r.z ∧ (∀ i < r.n, ok (pub i)) := by
  obtain ⟨pub, inst, L, S, hL, hsat, hsize, h8, hp2, hp5, hlost, hg, hz, ha, hsum, hmtp, hok⟩ :=
    epoch_hyps_of_rngC hr base hn (by omega)
  refine ⟨pub, inst, fun i => (S i).b.txs, fun i _ => ?_, fun i hi => ⟨?_, hmtp i hi⟩, hsum,
    epoch_systems_coreS r.n inst pub L hL hsat hsize h8 S r.lo hh hp2 hp5 hlost r.γ r.α r.z hg hz ha, hok⟩
  · rw [(S i).hparse]; rfl
  · rw [show Anc.PUB_H = 2 from rfl, hp2 i hi, ZMod.val_natCast, Nat.mod_eq_of_lt]
    exact Fields.lt_P (by omega)

/-- The ordinary context-aware range, without an additional per-block property. -/
theorem epoch_core_of_rng {r : Rng} (hr : RngOkP BlockPubOkC r) (hn : 0 < r.n) (hh : r.lo + r.n ≤ 2 ^ 23) :
    ∃ (pub : ℕ → ℕ → F) (inst : ℕ → ℕ → Inst) (txs : ℕ → List Spec.Block.Tx),
      (∀ i < r.n, (Spec.Block.parseBlock (Rb (inst i) (pub i))).map (·.txs) = some (txs i)) ∧
      (∀ i < r.n, (pub i Anc.PUB_H).val = r.lo + i ∧ MtpOk (inst i) (pub i)) ∧
      (∑ i ∈ Finset.range r.n, RunSum.pQ (pub i) Coin.PUB_S = r.s) ∧
      EpochCoreRules r.n r.lo pub txs r.γ r.α r.z := by
  obtain ⟨pub, inst, txs, hp, hm, hs, hc, _⟩ := epoch_core_of_rngFor hr (fun _ h => h) hn hh
  exact ⟨pub, inst, txs, hp, hm, hs, hc⟩

end StarkedAir.Block

namespace StarkedAir.Circuit.RecCR

open StarkedAir StarkedAir.Circuit StarkedAir.Block Q Spec.Blake2s
open StarkedAir.Circuit.BlockTree (SumOkP leafVec Linked')
open StarkedAir.Circuit.BlockRec
open StarkedAir.Circuit.BlockNode

variable {Acc SatC : List Word → List Word → Prop} {VGates : (ℕ → Q) → ℕ → List ℕ → List ℕ → Prop}
  {leafH : ℕ → List Word} {nodeH : List Word} {nw : List Word → ℕ → Q} {lw : ℕ → List Word → ℕ → F}

/-- **The epoch's blocks are proven with the connect rules' hypotheses, up to a named collision.** With
block leaves guaranteeing `LeafAt BlockPubOkC` (the block system and the height-derived context), a
verified forest of `n ≥ 1` blocks from height `(v₀ 0)`, below height `2^30`, gives every block hypothesis
of `Block.epoch_systems_coreS` (so BIP68 by height and by time and the full sigop cost follow, with the
set balance, as that theorem states), and each block's previous median time past is proven (`MtpOk`). -/
theorem forest_epochCW (T : TrustW Acc SatC VGates leafH nodeH blockNodeProgram (LeafAt BlockPubOkC) nw lw)
    (hl : ∀ L, (leafH L).length = 8) (hn : nodeH.length = 8)
    (t0 : BlockRec.Tree) (v0 : ℕ → F) (rest : List (BlockRec.Tree × (ℕ → F)))
    (h0 : Acc (t0.hash leafH nodeH) (sumDigest (t0.key leafH nodeH) v0))
    (hs : ∀ tv ∈ rest, Acc (tv.1.hash leafH nodeH) (sumDigest (tv.1.key leafH nodeH) tv.2))
    (hlink : Linked' v0 (rest.map Prod.snd)) (hch : ∀ tv ∈ rest, ∀ i < 12, tv.2 (7 + i) = v0 (7 + i)) :
    (∃ n, 0 < n ∧ ((v0 0).val + n ≤ 2 ^ 30 →
      ∃ (pub : ℕ → ℕ → F) (inst : ℕ → ℕ → Inst) (L : ℕ → ℕ → ℕ) (_ : ∀ i, Setup (inst i) (pub i) (L i 1)),
      (∀ i < n, ∀ c < 15, (inst i c).logSize = L i c) ∧ (∀ i < n, hashSys.SatisfiedExt (inst i) (pub i) []) ∧
      (∀ i < n, SizeOk (L i)) ∧ (∀ i < n, 8 ≤ L i 7) ∧ (∀ i < n, pub i 2 = (((v0 0).val + i : ℕ) : F)) ∧
      (∀ i < n, pub i 5 = if Spec.Block.CSV_HEIGHT ≤ (v0 0).val + i then 1 else 0) ∧
      (∀ i < n, pub i Coin.PUB_LOST = if Spec.Coins.bip30Lost ((v0 0).val + i) then 1 else 0) ∧
      (∀ i < n, FpWalk.gQ (pub i) = RunSum.pQ v0 7) ∧ (∀ i < n, RunSum.pQ (pub i) Coin.PUB_Z = RunSum.pQ v0 11) ∧
      (∀ i < n, ∀ k < Coin.W, RunSum.pQ (pub i) (Coin.PUB_ALPHA k) = RunSum.pQ v0 15 ^ k) ∧
      ∑ i ∈ Finset.range n, RunSum.pQ (pub i) Coin.PUB_S =
        RunSum.pQ v0 2 + ((rest.map Prod.snd).map fun v => RunSum.pQ v 2).sum ∧
      (∀ i < n, MtpOk (inst i) (pub i)))) ∨
      Collides (forestPairs leafH nodeH nw lw t0 v0 rest) := by
  rcases forest_soundW (ok := BlockPubOkC) T hl hn t0 v0 rest h0 hs hlink hch with ⟨n, hn0, hr⟩ | c
  · refine Or.inl ⟨n, hn0, fun hh => ?_⟩
    obtain ⟨pub, inst, L, S, hL, hsat, hsize, h8, hp2, hp5, hlost, hg, hz, ha, hsum, hmtp, _⟩ :=
      epoch_hyps_of_rngC hr (fun _ h => h) hn0 hh
    exact ⟨pub, inst, L, S, hL, hsat, hsize, h8, hp2, hp5, hlost, hg, hz, ha, hsum, hmtp⟩
  · exact Or.inr c

end StarkedAir.Circuit.RecCR

namespace StarkedAir.Circuit.EpochChain

open StarkedAir StarkedAir.Circuit StarkedAir.Block Q Spec.Blake2s
open StarkedAir.Circuit.BlockRec (H)
open StarkedAir.Circuit.RecCR (LeafAt Collides)
open StarkedAir.Circuit.EpochRoot (epochRoot parts seedMsg digestWords)

private theorem sum_range_list {A : Type} [AddCommMonoid A] (f : ℕ → A) : ∀ n : ℕ,
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_list f n]
    simp

private theorem pQ_sum_range (v : ℕ → ℕ → F) (k : ℕ) : ∀ n : ℕ,
    (∑ i ∈ Finset.range n, RunSum.pQ (v i) k) =
      Spec.QM31.toQ ⟨∑ i ∈ Finset.range n, v i k, ∑ i ∈ Finset.range n, v i (k + 1),
        ∑ i ∈ Finset.range n, v i (k + 2), ∑ i ∈ Finset.range n, v i (k + 3)⟩
  | 0 => by simp [Spec.QM31.toQ_zero]
  | n + 1 => by
    simp only [Finset.sum_range_succ]
    rw [pQ_sum_range v k n, RunSum.pQ, ← Spec.QM31.toQ_add]
    rfl

/-- The block witnesses and connect rules of exactly the range in an epoch opening. -/
def Open.ConnectRules (o : Open) (x : ℕ → F) (extra : (ℕ → F) → Prop := fun _ => True) : Prop :=
  ∃ (r : Rng) (pub : ℕ → ℕ → F) (inst : ℕ → ℕ → Inst) (txs : ℕ → List Spec.Block.Tx),
    r.lo = o.lo ∧ r.n = o.hi + 1 - o.lo ∧
    r.s = RunSum.pQ x 0 ∧ r.nin = (x 4).val ∧
    r.γ = RunSum.pQ x 5 ∧ r.z = RunSum.pQ x 9 ∧ r.α = RunSum.pQ x 13 ∧
    (∀ i < r.n, (Spec.Block.parseBlock (Rb (inst i) (pub i))).map (·.txs) = some (txs i)) ∧
    (∀ i < r.n, (pub i Anc.PUB_H).val = r.lo + i ∧ MtpOk (inst i) (pub i)) ∧
    (∑ i ∈ Finset.range r.n, RunSum.pQ (pub i) Coin.PUB_S = r.s) ∧
    EpochCoreRules r.n r.lo pub txs r.γ r.α r.z ∧ (∀ i < r.n, extra (pub i))

variable {Acc SatC : List Word → List Word → Prop} {VGates : (ℕ → Q) → ℕ → List ℕ → List ℕ → Prop}
  {leafH : ℕ → List Word} {nodeH : ℕ → ℕ → List Word} {rootH : ℕ → Bool → ℕ → List Word}
  {joinH : EpochJoin.Variant → List Word} {nw : ℕ → ℕ → List Word → ℕ → Q}
  {lw : ℕ → List Word → ℕ → F} {rootW : ℕ → Bool → ℕ → List Word → ℕ → Q}
  {joinW : EpochJoin.Variant → List Word → ℕ → Q}

private def restInput (e : Ep) (p : Bool) (ρ : ℕ → Q) (j : ℕ) : F :=
    (ρ ((parts e.sh.M p).dpubs.getD j 0)).a

private def openedRest (M : ℕ) (x : ℕ → F) : List Word :=
    (List.range (17 + 16 * M)).map fun j => BitVec.ofNat 32 (x j).val

noncomputable def epochCorePairs (leafH : ℕ → List Word) (nodeH : ℕ → ℕ → List Word)
    (nw : ℕ → ℕ → List Word → ℕ → Q) (lw : ℕ → List Word → ℕ → F)
    (rootW : ℕ → Bool → ℕ → List Word → ℕ → Q) (e : Ep) (p : Bool) (m : ℕ) (x : ℕ → F) :
    List (List Word × List Word) :=
  let ρ := rootW e.sh.M p e.sh.s (e.out leafH nodeH p)
  (openedRest e.sh.M (restInput e p ρ), openedRest m x) ::
    rootPairs leafH nodeH nw lw e.sh.M p e.sh.ts ρ (rootRest p e.o)

/-- The expected first height of a child, obtained by counting the leaves of preceding shapes. -/
def Ep.childBase (e : Ep) (i : ℕ) : ℕ := e.o.lo + ∑ j ∈ Finset.range i, (e.sh.ts j).blockCount

private theorem flat_block_get {A : Type} (f : ℕ → ℕ → A) {i j : ℕ} (hj : j < 16) :
    ∀ n, i < n →
      (((List.range n).flatMap fun k => (List.range 16).map (f k))[16 * i + j]?) = some (f i j) := by
  have hL : ∀ n : ℕ,
      ((List.range n).flatMap fun k => (List.range 16).map (f k)).length = 16 * n := by
    intro n
    simp [List.length_flatMap]
    omega
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hin
    rw [List.range_succ (n := n), List.flatMap_append]
    by_cases hlt : i < n
    · rw [List.getElem?_append_left (by rw [hL]; omega)]
      exact ih hlt
    · have hei : i = n := by omega
      rw [List.getElem?_append_right (by rw [hL]; omega), hL, show 16 * i + j - 16 * n = j by omega]
      simp [List.getElem?_range hj, hei]

/-- An epoch root proved with the context-aware leaves gives the connect rules for its opening. -/
theorem root_connectRulesFor {extra : (ℕ → F) → Prop} {bad : Prop} (T : TrustEW Acc SatC VGates leafH nodeH rootH joinH (LeafAt BlockPubOkC) nw lw rootW joinW)
    (hl : ∀ L, (leafH L).length = 8) (hn : ∀ a v, (nodeH a v).length = 8)
    (e : Ep) (p : Bool) (he : e.sh.Ok) (hb : e.o.hi + 1 ≤ 2 ^ 23)
    (hroot : RootOk leafH nodeH rootH SatC e p)
    (m : ℕ) (x : ℕ → F) (hrest : e.o.rest = H (openedRest m x))
    (extend : ∀ i < m, ∀ v : ℕ → F, (v 0).val = e.childBase i → (v 1).val = (e.sh.ts i).blockCount →
      (∀ j < 16, v (19 + j) = x (17 + 16 * i + j)) →
      BlockTree.SumOkP BlockPubOkC v → BlockTree.SumOkP (fun p => BlockPubOkC p ∧ extra p) v ∨ bad) :
    e.o.ConnectRules x extra ∨ Collides (epochCorePairs leafH nodeH nw lw rootW e p m x) ∨ bad := by
  obtain ⟨hsat, hwf, hlohi, hhi⟩ := hroot
  obtain ⟨h0, hM, hok⟩ := he
  obtain ⟨h, hd, hg⟩ := T.rootCircuit _ _ _ _ hsat
  set ρ := rootW e.sh.M p e.sh.s (e.out leafH nodeH p) with hρ
  have hr : 4 * (parts e.sh.M p).dpubs.length < 2 ^ 32 := by rw [dpubs_length]; omega
  have hs : 4 * (seedMsg e.sh.M p).length < 2 ^ 32 := by
    rw [EpochRoot.seedMsg_eq, ← List.length_map (f := word ∘ ρ), EpochRoot.root_seedMsg h]
    cases p <;> simp [EpochRoot.semSeed, List.length_flatMap, EpochRoot.parts, EpochRoot.inputs,
      guessHash] <;> omega
  have hd' : wordsOf ρ (epochRoot e.sh.M p).results =
      H (e.sh.key leafH nodeH ++ rootRest p e.o) := by rw [hd, Ep.out, rootMsg_split]
  rcases root_childrenCountW T.toTrustKW hl hn (by omega) hr e.sh.ts hok h hg _ hd' with
    ⟨kids, hdrop⟩ | collision
  · rw [digestWords_drop] at hdrop
    have hf8 : (parts e.sh.M p).inp.res.fin.length = 8 := by show ((List.range 8).map _).length = 8; simp
    have hp8 : (parts e.sh.M p).inp.res.prev.length = 8 := by show ((List.range 8).map _).length = 8; simp
    unfold rootRest at hdrop
    obtain ⟨h1, hdrest⟩ := List.append_inj hdrop (by cases p <;> simp [hf8, hp8, hwf.1, hwf.2.1])
    obtain ⟨-, h2⟩ := List.append_inj h1 (by cases p <;> simp [hf8, hp8, hwf.1, hwf.2.1])
    simp only [List.cons.injEq, and_true] at h2
    obtain ⟨xl, xh⟩ := h2
    have elo := ofNat_inj (val_lt32 _) (show e.o.lo < 2 ^ 32 by omega) xl
    have ehi := ofNat_inj (val_lt32 _) (show e.o.hi < 2 ^ 32 by omega) xh
    let v := fun i => BlockRec.childSum ρ (BlockNodeK.kid i)
    let vs := (List.range (e.sh.M - 1)).map fun i => v (i + 1)
    let r : Rng := ⟨e.o.lo, e.o.hi + 1 - e.o.lo, RunSum.pQ (v 0) 2 + (vs.map fun w => RunSum.pQ w 2).sum,
      (v 0 6).val + (vs.map fun w => (w 6).val).sum,
      RunSum.pQ (v 0) 7, RunSum.pQ (v 0) 11, RunSum.pQ (v 0) 15⟩
    have hwords : EpochRoot.restWords ρ e.sh.M p = openedRest e.sh.M (restInput e p ρ) := by
      unfold EpochRoot.restWords openedRest restInput
      rw [← dpubs_length e.sh.M p]
      conv => lhs; rw [BlockNodeK.list_eq_map_getD (parts e.sh.M p).dpubs, List.map_map]
      rfl
    have hhash : H (openedRest e.sh.M (restInput e p ρ)) = H (openedRest m x) := by
      rw [← hwords, ← hrest, H]
      simpa only [EpochRoot.restWords, List.length_map] using hdrest
    rcases RecCR.H_eqC _ _ hhash with hxx | col
    swap
    · exact Or.inr (Or.inl (RecCR.collides_head col))
    have hm : e.sh.M = m := by
      have hh := congrArg List.length hxx
      simp only [openedRest, List.length_map, List.length_range] at hh
      omega
    subst m
    have hget : ∀ j < 17 + 16 * e.sh.M, x j = restInput e p ρ j := by
      intro j hj
      have hh := congrArg (fun l : List Word => l.getD j 0) hxx
      simp only [openedRest, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some] at hh
      exact (ZMod.val_injective P (ofNat_inj (val_lt32 _) (val_lt32 _) hh)).symm
    let sr := EpochRoot.sumReg (fun i => (BlockNodeK.kid i).res.pubs) (parts e.sh.M p).lk.next (e.sh.M - 1)
    have hsreg : ∀ j < 5, restInput e p ρ j = (ρ (sr j)).a := by
      intro j hj
      interval_cases j <;> rfl
    have hchal : ∀ j < 12, restInput e p ρ (5 + j) = v 0 (7 + j) := by
      intro j hj
      interval_cases j <;> rfl
    have bounds : ∀ i < e.sh.M, (v i 0).val < 2 ^ 30 ∧ (v i 1).val < 2 ^ 30 ∧ (v i 6).val < 2 ^ 30 := by
      intro i hi
      obtain ⟨_, _, _, ha, hb, hc, _⟩ := (kids i hi).1
      exact ⟨ha, hb, hc⟩
    have sound := EpochRoot.root_sound h0 h hs (fun i hi => (bounds i hi).2.2)
    have sums := sound.2.2.2
    have hposKid : ∀ i < e.sh.M, (v i 0).val = e.childBase i := by
      intro i
      induction i with
      | zero =>
        intro _
        change (ρ ((BlockNodeK.kid 0).res.pubs BlockNode.LO)).a.val = _
        have h0 := congrArg (fun q : Q => q.a.val) sound.1.1
        rw [h0, elo]
        simp [Ep.childBase]
      | succ i ih =>
        intro hi
        have hstep := congrArg Q.a (sound.1.2.1 i hi)
        rw [add_a] at hstep
        change v (i + 1) 0 = v i 0 + v i 1 at hstep
        rw [hstep, EpochRoot.val_add_lt30 (bounds i (by omega)).1 (bounds i (by omega)).2.1,
          ih (by omega), (kids i (by omega)).2, Ep.childBase, Ep.childBase, Finset.sum_range_succ, Nat.add_assoc]
    have hrootLimb : ∀ i < e.sh.M, ∀ j < 16, v i (19 + j) = x (17 + 16 * i + j) := by
      intro i hi j hj
      rw [hget _ (by omega)]
      unfold restInput
      have hA : (parts e.sh.M p).dpubs =
          (parts e.sh.M p).sm.res ++ ((List.range 12).map fun j => (BlockNodeK.kid 0).res.pubs (7 + j)) ++
            ((List.range e.sh.M).flatMap fun i => (List.range 16).map fun k => (BlockNodeK.kid i).res.pubs (19 + k)) := rfl
      have h5 : (parts e.sh.M p).sm.res.length = 5 := by
        show ((List.range 5).map _).length = 5
        simp
      rw [hA, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [h5]; omega), List.length_append, h5, List.length_map, List.length_range]
      rw [show 17 + 16 * i + j - (5 + 12) = 16 * i + j by omega, flat_block_get _ hj _ hi]
      rfl
    by_cases hbad : bad
    · exact Or.inr (Or.inr hbad)
    have strengthen : ∀ i < e.sh.M, BlockTree.SumOkP BlockPubOkC (v i) →
        BlockTree.SumOkP (fun p => BlockPubOkC p ∧ extra p) (v i) := fun i hi hs =>
      (extend i hi _ (hposKid i hi) (kids i hi).2 (hrootLimb i hi) hs).resolve_right hbad
    rcases rootK_epochForW T.toTrustKW hl hn h0 (by omega) hr hs e.sh.ts hok h hg _ hd' strengthen with
      ⟨-, hblocks, -⟩ | col
    swap
    · exact Or.inr (Or.inl (col.mono fun _ hm => List.mem_cons_of_mem _ hm))
    rw [elo, ehi] at hblocks
    have heach : ∀ j < 4, x j = ∑ i ∈ Finset.range e.sh.M, v i (2 + j) := by
      intro j hj
      rw [hget j (by omega), hsreg j (by omega)]
      exact sums.1 j (by omega)
    have hsum : r.s = RunSum.pQ x 0 := by
      change RunSum.pQ (v 0) 2 + (vs.map fun w => RunSum.pQ w 2).sum = _
      have hm : e.sh.M = (e.sh.M - 1) + 1 := by omega
      have hf := pQ_sum_range v 2 e.sh.M
      conv at hf => lhs; rw [hm, Finset.sum_range_succ', sum_range_list]
      have hpq : RunSum.pQ x 0 = Spec.QM31.toQ
          ⟨∑ i ∈ Finset.range e.sh.M, v i 2, ∑ i ∈ Finset.range e.sh.M, v i 3,
            ∑ i ∈ Finset.range e.sh.M, v i 4, ∑ i ∈ Finset.range e.sh.M, v i 5⟩ := by
        simpa [RunSum.pQ, heach 0 (by decide), heach 1 (by decide), heach 2 (by decide), heach 3 (by decide)]
      rw [hpq, ← hf]
      simp only [vs, List.map_map, Function.comp_def, add_comm]
    have hcount : r.nin = (x 4).val := by
      rw [hget 4 (by omega), hsreg 4 (by decide), sums.2.1]
      change (v 0 6).val + (vs.map fun w => (w 6).val).sum = _
      have hm : e.sh.M = (e.sh.M - 1) + 1 := by omega
      conv => rhs; rw [hm, Finset.sum_range_succ', sum_range_list]
      simp only [vs, List.map_map, Function.comp_def, add_comm]
      rfl
    have hx : ∀ j < 12, x (5 + j) = v 0 (7 + j) :=
      fun j hj => (hget _ (by omega)).trans (hchal j hj)
    have hγ : r.γ = RunSum.pQ x 5 := by
      change RunSum.pQ (v 0) 7 = _
      unfold RunSum.pQ
      rw [show x 5 = v 0 7 from hx 0 (by decide), show x 6 = v 0 8 from hx 1 (by decide),
        show x 7 = v 0 9 from hx 2 (by decide), show x 8 = v 0 10 from hx 3 (by decide)]
    have hz : r.z = RunSum.pQ x 9 := by
      change RunSum.pQ (v 0) 11 = _
      unfold RunSum.pQ
      rw [show x 9 = v 0 11 from hx 4 (by decide), show x 10 = v 0 12 from hx 5 (by decide),
        show x 11 = v 0 13 from hx 6 (by decide), show x 12 = v 0 14 from hx 7 (by decide)]
    have hα : r.α = RunSum.pQ x 13 := by
      change RunSum.pQ (v 0) 15 = _
      unfold RunSum.pQ
      rw [show x 13 = v 0 15 from hx 8 (by decide), show x 14 = v 0 16 from hx 9 (by decide),
        show x 15 = v 0 17 from hx 10 (by decide), show x 16 = v 0 18 from hx 11 (by decide)]
    have hpos : 0 < r.n := by change 0 < e.o.hi + 1 - e.o.lo; omega
    have hbound : r.lo + r.n ≤ 2 ^ 23 := by change e.o.lo + (e.o.hi + 1 - e.o.lo) ≤ 2 ^ 23; omega
    obtain ⟨pub, inst, txs, hp, hm, hs, hc, hx⟩ := epoch_core_of_rngFor (r := r) hblocks (fun _ hp => hp.1) hpos hbound
    exact Or.inl ⟨r, pub, inst, txs, rfl, rfl, hsum, hcount, hγ, hz, hα, hp, hm, hs, hc, fun i hi => (hx i hi).2⟩
  · exact Or.inr (Or.inl (collision.mono fun _ hm => List.mem_cons_of_mem _ hm))


theorem root_connectRules (T : TrustEW Acc SatC VGates leafH nodeH rootH joinH (LeafAt BlockPubOkC) nw lw rootW joinW)
    (hl : ∀ L, (leafH L).length = 8) (hn : ∀ a v, (nodeH a v).length = 8)
    (e : Ep) (p : Bool) (he : e.sh.Ok) (hb : e.o.hi + 1 ≤ 2 ^ 23)
    (hroot : RootOk leafH nodeH rootH SatC e p)
    (m : ℕ) (x : ℕ → F) (hrest : e.o.rest = H (openedRest m x)) :
    e.o.ConnectRules x ∨ Collides (epochCorePairs leafH nodeH nw lw rootW e p m x) := by
  rcases root_connectRulesFor (extra := fun _ => True) (bad := False) T hl hn e p he hb hroot m x hrest
    (fun _ _ _ _ _ _ hs => Or.inl (hs.mono fun _ hp => ⟨hp, trivial⟩)) with hc | col | hf
  · exact Or.inl hc
  · exact Or.inr col
  · exact False.elim hf

end StarkedAir.Circuit.EpochChain
