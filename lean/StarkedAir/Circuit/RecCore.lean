/-
The seal's accepted epoch openings give the connect rules under the context-aware leaf guarantee.
-/
import StarkedAir.Circuit.ChainSealTCompose
import StarkedAir.Circuit.RecCtx
import StarkedAir.Spec.Mmr

namespace StarkedAir.Circuit.ChainSeal

open StarkedAir StarkedAir.Circuit Q Spec.Blake2s
open StarkedAir.Circuit.BlockRec (H)
open StarkedAir.Circuit.EpochChain (Chain Ep RootOk TrustEW epochCorePairs root_connectRules)
open StarkedAir.Circuit.RecCR (LeafAt Collides)

open StarkedAir.Spec.Sha256 (State)
open StarkedAir.Circuit.BlockTree (rootFrom)
open StarkedAir.Spec.Mmr (CollidesIn)

/-- The pairs of internal nodes compared when opening the same perfect root as two leaf sequences. -/
def rootLeafPairs (f g : ℕ → State) : ℕ → ℕ → List ((State × State) × (State × State))
  | 0, _ => []
  | l + 1, s =>
    let t := s + 2 ^ l
    ((rootFrom f l s, rootFrom f l t), (rootFrom g l s, rootFrom g l t)) ::
      (rootLeafPairs f g l s ++ rootLeafPairs f g l t)

private theorem root_leaves_eq (f g : ℕ → State) :
    ∀ l s, rootFrom f l s = rootFrom g l s →
      (∀ i < 2 ^ l, f (s + i) = g (s + i)) ∨ CollidesIn (rootLeafPairs f g l s) := by
  intro l
  induction l with
  | zero =>
    intro s h
    left
    intro i hi
    have e : i = 0 := by omega
    simpa only [e, Nat.add_zero, rootFrom] using h
  | succ l ih =>
    intro s h
    let t := s + 2 ^ l
    let x := (rootFrom f l s, rootFrom f l t)
    let y := (rootFrom g l s, rootFrom g l t)
    by_cases he : x = y
    · rcases ih s (congrArg Prod.fst he) with hl | ⟨pq, hpq, hne, hc⟩
      swap
      · exact Or.inr ⟨pq, List.mem_cons_of_mem _ (List.mem_append_left _ hpq), hne, hc⟩
      rcases ih t (congrArg Prod.snd he) with hr | ⟨pq, hpq, hne, hc⟩
      swap
      · exact Or.inr ⟨pq, List.mem_cons_of_mem _ (List.mem_append_right _ hpq), hne, hc⟩
      left
      intro i hi
      by_cases hlt : i < 2 ^ l
      · exact hl i hlt
      · have hb : i - 2 ^ l < 2 ^ l := by rw [pow_succ] at hi; omega
        have e : t + (i - 2 ^ l) = s + i := by dsimp [t]; omega
        simpa only [e] using hr _ hb
    · exact Or.inr ⟨(x, y), List.mem_cons_self, he, h⟩

/-- The proof's previous median time is the one computed over the authenticated header chain,
with the zero value at heights 0–10 specified by D-060. -/
def MtpFromHeaders (hs : ℕ → ℕ → Spec.Sha256.Word) (p : ℕ → F) : Prop :=
  let height := (p Block.Anc.PUB_H).val
  Block.Anc.mtpOf p = if height < Block.Anc.NANC then 0 else Spec.Bitcoin.medianTimePast
    ((List.range Block.Anc.NANC).map (fun k => Spec.Bitcoin.timeOf (hs (height - Block.Anc.NANC + k)))).reverse

private theorem eq_of_state_words {a b : State}
    (h : ∀ w < 8, Spec.HeaderTree.stWord a w = Spec.HeaderTree.stWord b w) : a = b := by
  cases a
  cases b
  have ha := h 0 (by decide)
  have hb := h 1 (by decide)
  have hc := h 2 (by decide)
  have hd := h 3 (by decide)
  have he := h 4 (by decide)
  have hf := h 5 (by decide)
  have hg := h 6 (by decide)
  have hh := h 7 (by decide)
  simp only [Spec.HeaderTree.stWord] at ha hb hc hd he hf hg hh
  subst ha hb hc hd he hf hg hh
  rfl

private theorem packed_word_of_limbs {v : ℕ → F} {H : State}
    (h : ∀ j < 16, v (19 + j) = (HeaderTree.limbsOf H).getD j 0) {w : ℕ} (hw : w < 8) :
    word ⟨v (19 + 2 * w), v (19 + 2 * w + 1), 0, 0⟩ = Spec.HeaderTree.stWord H w := by
  have h0 := h (2 * w) (by omega)
  have h1 := h (2 * w + 1) (by omega)
  rw [HeaderTree.limbsOf_get (by omega), show 2 * w / 2 = w by omega, show 2 * w % 2 = 0 by omega] at h0
  rw [HeaderTree.limbsOf_get (by omega), show (2 * w + 1) / 2 = w by omega, show (2 * w + 1) % 2 = 1 by omega] at h1
  change BitVec.ofNat 32 ((v (19 + 2 * w)).val + 65536 * (v (19 + 2 * w + 1)).val) = _
  rw [h0, Nat.add_assoc, h1, ZMod.val_natCast, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (Block.Fields.lt_P (by have := StarkedAir.Sha256.half16_lt (Spec.HeaderTree.stWord H w) 0; omega)),
    Nat.mod_eq_of_lt (Block.Fields.lt_P (by have := StarkedAir.Sha256.half16_lt (Spec.HeaderTree.stWord H w) 1; omega)),
    ← StarkedAir.Sha256.half16_split]
  simp

/-- Strengthen the proven child summary using its authenticated header-subtree root. The same
public inputs witness the block rules and the MTP equality. -/
theorem child_mtp_onChain {v : ℕ → F} (h : BlockTree.SumOkP Block.BlockPubOkC v)
    {hs : ℕ → ℕ → Spec.Sha256.Word} {level : ℕ}
    (hcount : (v 1).val = 2 ^ level)
    (hlink : ∀ j, 1 ≤ j → j < (v 0).val + 2 ^ level →
      Spec.Bitcoin.prevHash (hs j) = Spec.Bitcoin.sha256d (hs (j - 1)))
    (hroot : ∀ w < 8, word ⟨v (19 + 2 * w), v (19 + 2 * w + 1), 0, 0⟩ = Spec.HeaderTree.stWord
      (rootFrom (fun i => Spec.Bitcoin.sha256d (hs ((v 0).val + i))) level 0) w)
    (hsha : ∀ j < (v 0).val + 2 ^ level, ∀ a, Spec.Block.stateBytes (Spec.Bitcoin.sha256d a) =
      Spec.Block.stateBytes (Spec.Bitcoin.sha256d (hs j)) → ∀ w < 20, a w = hs j w) :
    BlockTree.SumOkP (fun p => Block.BlockPubOkC p ∧ MtpFromHeaders hs p) v ∨
    ∃ pub : ℕ → ℕ → F,
      (∀ i < 2 ^ level, Block.BlockPubOkC (pub i)) ∧
      (∀ j < 16, v (19 + j) = (HeaderTree.limbsOf (rootFrom (fun i => BlockTree.hashOf (pub i)) level 0)).getD j 0) ∧
      CollidesIn (rootLeafPairs (fun i => BlockTree.hashOf (pub i))
        (fun i => Spec.Bitcoin.sha256d (hs ((v 0).val + i))) level 0) := by
  obtain ⟨l, pub, hc, hlo, hn, hnin, hb, hsum, hni, hr, hseed⟩ := h
  have he : l = level := Nat.pow_right_injective (by decide : 2 ≤ 2) (hc.symm.trans hcount)
  subst l
  have hm : rootFrom (fun i => BlockTree.hashOf (pub i)) level 0 =
      rootFrom (fun i => Spec.Bitcoin.sha256d (hs ((v 0).val + i))) level 0 := by
    exact eq_of_state_words (fun w hw => (packed_word_of_limbs hr hw).symm.trans (hroot w hw))
  rcases root_leaves_eq _ _ level 0 hm with eq | col
  · refine Or.inl ⟨level, pub, hc, hlo, hn, hnin, fun i hi => ?_, hsum, hni, hr, hseed⟩
    have hp : ((pub i) Block.Anc.PUB_H).val = (v 0).val + i := by
      rw [show Block.Anc.PUB_H = 2 from rfl, (hb i hi).2.1, ZMod.val_natCast, Nat.mod_eq_of_lt]
      change (v 0).val + i < 2147483647
      rw [hcount] at hn
      omega
    refine ⟨⟨(hb i hi).1, ?_⟩, (hb i hi).2⟩
    unfold MtpFromHeaders
    rw [hp]
    exact Block.block_mtp_onChain (hb i hi).1.1 hp
      (fun j hj hji => hlink j hj (by omega)) (by simpa only [Nat.zero_add] using eq i hi) (fun j hj => hsha j (by omega))
  · exact Or.inr ⟨pub, fun i hi => (hb i hi).1, hr, col⟩

variable {Acc SatC : List Word → List Word → Prop}
  {VGates : (ℕ → Q) → ℕ → List ℕ → List ℕ → Prop}

private theorem root_ok_at {X : Ctx} {c : Chain Ep}
    (hv : c.Valid X.leafH X.nodeH X.rootH SatC) {i : ℕ} (hi : i < c.epochs.length) :
    RootOk X.leafH X.nodeH X.rootH SatC (epAt c i) (if i = 0 then c.gen else true) := by
  obtain ⟨h0, ht⟩ := EpochChain.Chain.Valid.roots hv
  rcases i with _ | i
  · have e : epAt c 0 = c.first := by
      have hh := Chain.epochs_head c
      rw [epAt, List.getD_eq_getElem _ _ hi]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hh
      exact Option.some.inj hh
    simpa only [e, if_true] using h0
  · have hm : epAt c (i + 1) ∈ c.epochs.tail := by
      rw [epAt, List.getD_eq_getElem _ _ hi]
      have e : c.epochs[i + 1] = c.epochs.tail[i]'(by rw [List.length_tail]; omega) := by simp
      rw [e]
      exact List.getElem_mem _
    simpa only [Nat.succ_ne_zero, if_false] using ht _ hm

private theorem shape_ok_all : ∀ c : Chain Ep, (c.map Ep.sh).Ok → c.All (fun e => e.sh.Ok)
  | .base _ _ _, h => h
  | .step c _, h => ⟨shape_ok_all c h.1, h.2⟩

private theorem opening_connectRules (X : Ctx)
    (T : TrustEW Acc SatC VGates X.leafH X.nodeH X.rootH X.joinH (LeafAt Block.BlockPubOkC) X.nw X.lw X.rootW X.joinW)
    (hl : ∀ L, (X.leafH L).length = 8) (hn : ∀ a v, (X.nodeH a v).length = 8)
    {c : Chain Ep} (hok : (c.map Ep.sh).Ok) (hv : c.Valid X.leafH X.nodeH X.rootH SatC)
    {i m : ℕ} (hi : i < c.epochs.length) (hb : (epAt c i).o.hi + 1 ≤ 2 ^ 23)
    (x : ℕ → F) (hrest : (epAt c i).o.rest = H ((List.range (17 + 16 * m)).map fun j => BitVec.ofNat 32 (x j).val)) :
    (epAt c i).o.ConnectRules x ∨
      Collides (epochCorePairs X.leafH X.nodeH X.nw X.lw X.rootW (epAt c i) (if i = 0 then c.gen else true) m x) :=
  root_connectRules T hl hn _ _ ((Chain.all_iff _ c).mp (shape_ok_all c hok) _ (epAt_mem hi))
    hb (root_ok_at hv hi) m x hrest

/-- An accepted seal with context-aware block leaves gives the connect rules for each epoch, along with
its proven set passes. The range bound is the one used by the block-level transition theorem. -/
theorem seal_soundCore (X : Ctx) {sealH : List Word} {ms : List ℕ} {gen : Bool}
    (T : TrustEW Acc SatC VGates X.leafH X.nodeH X.rootH X.joinH (LeafAt Block.BlockPubOkC) X.nw X.lw X.rootW X.joinW)
    (TS : RecCR.TrustW Acc SatC VGates X.leafS X.nodeS SetTree.setNodeProgram (SetPass.LeafAtS SetPass.SegOk) X.nwS X.lwS)
    (TC : ∀ d, SatC sealH d → Holds (X.sealW d) (chainSeal ms gen).ops ∧
      wordsOf (X.sealW d) (chainSeal ms gen).results = d ∧ BlockRec.HookGates VGates (X.sealW d) (chainSeal ms gen).ops)
    (hl : ∀ L, (X.leafH L).length = 8) (hn : ∀ a v, (X.nodeH a v).length = 8)
    (hr : ∀ M p s, (X.rootH M p s).length = 8) (hj : ∀ v, (X.joinH v).length = 8)
    (hlS : ∀ L, (X.leafS L).length = 8) (hnS : X.nodeS.length = 8)
    (c : Chain Ep) (hok : (c.map Ep.sh).Ok) (hw : c.All (fun e => e.o.Fits))
    (hgen : c.gen = false → c.first.o.prev = List.replicate 8 0)
    (hlen : c.epochs.length = ms.length) (hcg : c.gen = !gen) (hms : ∀ i < ms.length, ms.getD i 0 ≤ 64)
    (hb : ∀ i < ms.length, (epAt c i).o.hi + 1 ≤ 2 ^ 23)
    (hB : 4 * (16 + 16 * nSets ms.length gen) < 2 ^ 32)
    (ts : ℕ → BlockRec.Tree) (W : List Word) (hW : W.length = 29)
    (hacc : Acc sealH (H (sealMsg X ms gen c ts W))) :
    (∀ i < ms.length,
      (∃ (x : ℕ → F) (cE cB : ℕ) (SE SB : Spec.SetFile.St Spec.QM31.QM) (rE rB : Spec.Sha256.State),
        EpochOk ts gen i (epAt c i) (ms.getD i 0) x cE cB SE SB rE rB ∧
        ((epAt c i).o.ConnectRules x ∨ Collides
          (epochCorePairs X.leafH X.nodeH X.nw X.lw X.rootW (epAt c i) (if i = 0 then c.gen else true) (ms.getD i 0) x)))) ∨
    Collides (sealPairs X ms gen c ts W) := by
  rcases seal_soundW X T TS TC hl hn hr hj hlS hnS c hok hw hgen hlen hcg hms hB ts W hW hacc with
    ⟨x, cE, cB, SE, SB, rE, rB, hv, he, -⟩ | collision
  · left
    intro i hi
    have hi' : i < c.epochs.length := hlen.symm ▸ hi
    exact ⟨x i, cE i, cB i, SE i, SB i, rE i, rB i, he i hi,
      opening_connectRules X T hl hn hok hv hi' (hb i hi) (x i) (he i hi).1⟩
  · exact Or.inr collision

/-- The expected path layout, from the epoch ranges and pinned child shapes. The native verifier
derives the positions and levels in `openHead` and uses those for its SEAL-T path checks. -/
def CorePathLayout (ms : List ℕ) (c : Chain Ep) (Y : HCtx) : Prop :=
  ∀ q < (childIdx ms).length,
    let (i, j) := (childIdx ms).getD q (0, 0)
    Y.pos q = (epAt c i).childBase j ∧ 2 ^ Y.lvl q = ((epAt c i).sh.ts j).blockCount

/-- A collision when opening an authenticated subtree at one of the checked paths. -/
def ChildHeaderCollision (ms : List ℕ) (x : ℕ → ℕ → F) (Y : HCtx) (hs : ℕ → ℕ → Spec.Sha256.Word) : Prop :=
  ∃ q < (childIdx ms).length, ∃ pub : ℕ → ℕ → F,
    (∀ i < 2 ^ Y.lvl q, Block.BlockPubOkC (pub i)) ∧
    (∀ w < 8,
      let (i, j) := (childIdx ms).getD q (0, 0)
      word ⟨x i (17 + 16 * j + 2 * w), x i (17 + 16 * j + 2 * w + 1), 0, 0⟩ =
        Spec.HeaderTree.stWord (rootFrom (fun k => BlockTree.hashOf (pub k)) (Y.lvl q) 0) w) ∧
    CollidesIn (rootLeafPairs (fun k => BlockTree.hashOf (pub k))
      (fun k => Spec.Bitcoin.sha256d (hs (Y.pos q + k))) (Y.lvl q) 0)

/-- SEAL-T gives the epoch connect rules with the median-time inputs tied to the authenticated
header chain, including the first 11 heights' zero-time convention. The SHA256d hypothesis is
second-preimage resistance for the authenticated headers. -/
theorem sealT_soundCore (X : Ctx) (Y : HCtx) {sealH : List Word} {ms : List ℕ} {gen : Bool} {D : ℕ}
    (hD : D ≤ 60)
    (T : TrustEW Acc SatC VGates X.leafH X.nodeH X.rootH X.joinH (LeafAt Block.BlockPubOkC) X.nw X.lw X.rootW X.joinW)
    (TS : RecCR.TrustW Acc SatC VGates X.leafS X.nodeS SetTree.setNodeProgram (SetPass.LeafAtS SetPass.SegOk) X.nwS X.lwS)
    (TH : RecCR.TrustWH Acc SatC VGates Y.leafH Y.nodeH Y.nw Y.lw)
    (TC : ∀ d, SatC sealH d → THolds ms gen D (X.sealW d) ∧
      wordsOf (X.sealW d) (chainSealT ms gen D).results = d ∧ BlockRec.HookGates VGates (X.sealW d) (chainSealT ms gen D).ops)
    (hl : ∀ L, (X.leafH L).length = 8) (hn : ∀ a v, (X.nodeH a v).length = 8)
    (hr : ∀ M p s, (X.rootH M p s).length = 8) (hj : ∀ v, (X.joinH v).length = 8)
    (hlS : ∀ L, (X.leafS L).length = 8) (hnS : X.nodeS.length = 8)
    (hlH : ∀ L, (Y.leafH L).length = 8) (hnH : Y.nodeH.length = 8)
    (c : Chain Ep) (hok : (c.map Ep.sh).Ok) (hw : c.All (fun e => e.o.Fits))
    (hgen : c.gen = false → c.first.o.prev = List.replicate 8 0)
    (hlen : c.epochs.length = ms.length) (hcg : c.gen = !gen) (hms : ∀ i < ms.length, ms.getD i 0 ≤ 64)
    (hb : ∀ i < ms.length, (epAt c i).o.hi + 1 ≤ 2 ^ 23)
    (hBk : 4 * (keyRegsT ms gen D).length < 2 ^ 32) (hBm : 4 * (80 + 3 * (childIdx ms).length) < 2 ^ 32)
    (ts : ℕ → BlockRec.Tree) (W : List Word) (hW : W.length = 29)
    (hN : PathNative ms D Y) (layout : CorePathLayout ms c Y)
    (hsha : ∀ hs a b, Spec.Bitcoin.SegmentValid Y.nH hs a b → a.height = 0 →
      ∀ j < Y.nH, ∀ h, Spec.Block.stateBytes (Spec.Bitcoin.sha256d h) =
        Spec.Block.stateBytes (Spec.Bitcoin.sha256d (hs j)) → ∀ w < 20, h w = hs j w)
    (htip : Y.tipW.length = 8) (hwork : Y.workW.length = 5)
    (hacc : Acc sealH (H (sealMsgT X ms gen c ts W D Y))) :
    (∃ (x : ℕ → ℕ → F) (cE cB : ℕ → ℕ) (SE SB : ℕ → Spec.SetFile.St Spec.QM31.QM) (rE rB : ℕ → State)
      (hs : ℕ → ℕ → Spec.Sha256.Word) (a : Spec.Bitcoin.SegIn) (b : Spec.Bitcoin.SegOut),
      Spec.Bitcoin.SegmentValid Y.nH hs a b ∧ a.height = 0 ∧
      ((Spec.Bitcoin.sha256d (hs 0) = genesisState ∧
        ∀ i < ms.length, EpochOk ts gen i (epAt c i) (ms.getD i 0) (x i) (cE i) (cB i) (SE i) (SB i) (rE i) (rB i) ∧
        ((epAt c i).o.ConnectRules (x i) (MtpFromHeaders hs) ∨ Collides
          (epochCorePairs X.leafH X.nodeH X.nw X.lw X.rootW (epAt c i) (if i = 0 then c.gen else true) (ms.getD i 0) (x i)) ∨
          ChildHeaderCollision ms x Y hs)) ∨
        CollidesIn (tPairs (sealRhoT X ms gen c ts W D Y) ms gen D Y.nH Y.pos Y.lvl
          ((List.range Y.nH).map fun j => Spec.Bitcoin.sha256d (hs j))))) ∨
    Collides (sealPairsT X ms gen c ts W D Y) := by
  rcases sealT_soundW X Y hD T TS TH TC hl hn hr hj hlS hnS hlH hnH c hok hw hgen hlen hcg hms hBk hBm
    ts W hW hN htip hwork hacc with ⟨x, cE, cB, SE, SB, rE, rB, hv, he, -, -, -, hs, hseg, -, -, -, hc⟩ | collision
  · refine Or.inl ⟨x, cE, cB, SE, SB, rE, rB, hs, _, _, hseg, rfl, ?_⟩
    rcases hc with ⟨hgenesis, hroots⟩ | pathCollision
    · left
      refine ⟨hgenesis, fun i hi => ⟨he i hi, ?_⟩⟩
      have hi' : i < c.epochs.length := hlen.symm ▸ hi
      have shape := (Chain.all_iff _ c).mp (shape_ok_all c hok) _ (epAt_mem hi')
      let e := epAt c i
      apply EpochChain.root_connectRulesFor T hl hn e _ shape (hb i hi) (root_ok_at hv hi') _ _ (he i hi).1
      intro j hj v hv0 hv1 hlimb hv
      have hm : (i, j) ∈ childIdx ms := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
      obtain ⟨q, hq, hix⟩ := List.getElem_of_mem hm
      have hidx : (childIdx ms).getD q (0, 0) = (i, j) := by rwa [List.getD_eq_getElem _ _ hq]
      have hloc := layout q hq
      rw [hidx] at hloc
      have hpos : Y.pos q = (v 0).val := hloc.1.trans hv0.symm
      have hlen : (v 1).val = 2 ^ Y.lvl q := hv1.trans hloc.2.symm
      have hn : (v 0).val + 2 ^ Y.lvl q ≤ Y.nH := by rw [← hpos]; exact hN.cbound _ hq
      have hroot : ∀ w < 8, word ⟨v (19 + 2 * w), v (19 + 2 * w + 1), 0, 0⟩ =
          Spec.HeaderTree.stWord (rootFrom (fun k => Spec.Bitcoin.sha256d (hs ((v 0).val + k))) (Y.lvl q) 0) w := by
        intro w hw
        have h := hroots q hq w hw
        rw [hidx] at h
        have hshift := BlockTree.rootFrom_shift (fun k => Spec.Bitcoin.sha256d (hs k)) (Y.pos q) (Y.lvl q) 0
        rw [Nat.add_zero] at hshift
        rw [hlimb (2 * w) (by omega), show 19 + 2 * w + 1 = 19 + (2 * w + 1) by omega,
          hlimb (2 * w + 1) (by omega), ← hpos, hshift]
        simpa only [Nat.add_assoc] using h
      rcases child_mtp_onChain hv hlen
        (fun k hk hkn => hseg.2.2.2.1 k (by omega) hk)
        hroot (fun k hk => hsha _ _ _ hseg rfl k (by omega)) with hh | ⟨pub, hblocks, hpub, col⟩
      · exact Or.inl hh
      · right
        refine ⟨q, hq, pub, hblocks, ?_, ?_⟩
        · intro w hw
          rw [hidx]
          dsimp only
          have h := packed_word_of_limbs hpub hw
          rw [hlimb (2 * w) (by omega), show 19 + 2 * w + 1 = 19 + (2 * w + 1) by omega,
            hlimb (2 * w + 1) (by omega)] at h
          simpa only [Nat.add_assoc] using h
        · rwa [hpos]
    · exact Or.inr pathCollision
  · exact Or.inr collision

end StarkedAir.Circuit.ChainSeal
