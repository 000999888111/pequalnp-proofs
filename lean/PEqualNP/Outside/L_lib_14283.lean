import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_lib_14283

open Finset
open scoped BigOperators

private def rMasks (N r : ℕ) : Finset (Finset (Fin N)) :=
  (univ : Finset (Fin N)).powersetCard r

private theorem mem_rMasks {N r : ℕ} {R : Finset (Fin N)} : R ∈ rMasks N r ↔ R.card = r := by
  simp [rMasks, Finset.mem_powersetCard]

private theorem rMasks_card (N r : ℕ) : (rMasks N r).card = Nat.choose N r := by
  simp [rMasks, Finset.card_powersetCard]

private def supportMask {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  univ.filter (fun i => x i = true)

private def maskedInput {N : ℕ} (x : Fin N → Bool) (R : Finset (Fin N)) (i : Fin N) : Bool :=
  x i && decide (i ∈ R)

private theorem masked_support {N : ℕ} (x : Fin N → Bool) (R : Finset (Fin N)) :
    supportMask (maskedInput x R) = R ∩ supportMask x := by
  ext i
  simp [supportMask, maskedInput, Bool.and_eq_true, and_comm]

private theorem hits_subset {N : ℕ} {Q Q' : Finset (Fin N)} (h : Q ⊆ Q') (R : Finset (Fin N)) :
    (R ∩ Q).card ≤ (R ∩ Q').card :=
  Finset.card_le_card (Finset.inter_subset_inter (Subset.refl _) h)

private def maskPayoff (p a b n : ℕ) : ℕ :=
  if p < n then b else if n = p then a else 0

private theorem payoff_mono {p a b : ℕ} (hab : a ≤ b) : Monotone (maskPayoff p a b) := by
  intro j k hjk
  unfold maskPayoff
  split_ifs <;> omega

private theorem sum_maskPayoff_mono {N r p a b : ℕ} (hab : a ≤ b)
    {Q Q' : Finset (Fin N)} (h : Q ⊆ Q') :
    (∑ R ∈ rMasks N r, maskPayoff p a b (R ∩ Q).card) ≤
      ∑ R ∈ rMasks N r, maskPayoff p a b (R ∩ Q').card :=
  Finset.sum_le_sum fun R _ => payoff_mono hab (hits_subset h R)

-- Intersection/complement bijection adapted from the proof at
-- 2542bc09172b9a850f785b3b7cd46f5951b959b9, lean/PEqualNP/Outside/L_lib_1487.lean.
private theorem exactHit_card {N : ℕ} (Q : Finset (Fin N)) (r j : ℕ) (hjr : j ≤ r) :
    ((rMasks N r).filter (fun R => (R ∩ Q).card = j)).card =
      Nat.choose Q.card j * Nat.choose (N - Q.card) (r - j) := by
  have recover₁ {A B : Finset (Fin N)} (hA : A ⊆ Q) (hB : B ⊆ univ \ Q) :
      (A ∪ B) ∩ Q = A := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hi | hi, hQ⟩
      · exact hi
      · exact False.elim ((Finset.mem_sdiff.mp (hB hi)).2 hQ)
    · exact fun hi => ⟨Or.inl hi, hA hi⟩
  have recover₂ {A B : Finset (Fin N)} (hA : A ⊆ Q) (hB : B ⊆ univ \ Q) :
      (A ∪ B) \ Q = B := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hi | hi, hQ⟩
      · exact False.elim (hQ (hA hi))
      · exact hi
    · exact fun hi => ⟨Or.inr hi, (Finset.mem_sdiff.mp (hB hi)).2⟩
  have H : ((Q.powersetCard j) ×ˢ ((univ \ Q).powersetCard (r - j))).card =
      ((rMasks N r).filter (fun R => (R ∩ Q).card = j)).card := by
    refine Finset.card_bij (fun U _ => U.1 ∪ U.2) ?_ ?_ ?_
    · intro U hU
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hU
      obtain ⟨hAs, hAc⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hBs, hBc⟩ := Finset.mem_powersetCard.mp hB
      have hd : Disjoint U.1 U.2 := Finset.disjoint_left.mpr fun i hi h'i =>
        (Finset.mem_sdiff.mp (hBs h'i)).2 (hAs hi)
      refine Finset.mem_filter.mpr ⟨mem_rMasks.mpr ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, hAc, hBc]; omega
      · rw [recover₁ hAs hBs, hAc]
    · intro A hA B hB he
      obtain ⟨hA₁, hA₂⟩ := Finset.mem_product.mp hA
      obtain ⟨hB₁, hB₂⟩ := Finset.mem_product.mp hB
      have hAs := (Finset.mem_powersetCard.mp hA₁).1
      have hA's := (Finset.mem_powersetCard.mp hA₂).1
      have hBs := (Finset.mem_powersetCard.mp hB₁).1
      have hB's := (Finset.mem_powersetCard.mp hB₂).1
      apply Prod.ext
      · rw [← recover₁ hAs hA's, ← recover₁ hBs hB's, he]
      · rw [← recover₂ hAs hA's, ← recover₂ hBs hB's, he]
    · intro R hR
      obtain ⟨hr, hj⟩ := Finset.mem_filter.mp hR
      have hrc := mem_rMasks.mp hr
      refine ⟨(R ∩ Q, R \ Q), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hj⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩, ?_⟩
        dsimp only
        have h := Finset.card_sdiff_add_card_inter R Q
        omega
      · rw [Finset.union_comm]; exact Finset.sdiff_union_inter R Q
  rw [← H, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ_sdiff, Fintype.card_fin]

private theorem highHit_card {N : ℕ} (Q : Finset (Fin N)) (r p : ℕ) :
    ((rMasks N r).filter (fun R => p < (R ∩ Q).card)).card =
      ∑ j ∈ Finset.Ioc p r, Nat.choose Q.card j * Nat.choose (N - Q.card) (r - j) := by
  rw [← Finset.sum_congr rfl (fun j hj => exactHit_card Q r j (Finset.mem_Ioc.mp hj).2),
    Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hR, hp⟩
    exact ⟨hR, hp, (Finset.card_le_card Finset.inter_subset_left).trans_eq (mem_rMasks.mp hR)⟩
  · exact fun ⟨hR, hp, _⟩ => ⟨hR, hp⟩

private theorem sum_maskPayoff {N r : ℕ} (Q : Finset (Fin N)) (p a b : ℕ) :
    (∑ R ∈ rMasks N r, maskPayoff p a b (R ∩ Q).card) =
      b * ((rMasks N r).filter (fun R => p < (R ∩ Q).card)).card +
      a * ((rMasks N r).filter (fun R => (R ∩ Q).card = p)).card := by
  calc
    _ = ∑ R ∈ rMasks N r,
        ((if p < (R ∩ Q).card then b else 0) + (if (R ∩ Q).card = p then a else 0)) := by
      apply Finset.sum_congr rfl
      intro R _
      unfold maskPayoff
      split_ifs <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [Nat.mul_comm]

private theorem card_rMasks_subtype_filter {N r : ℕ} (g : Finset (Fin N) → Bool) :
    ((univ : Finset ↥(rMasks N r)).filter (fun R => g R.val = true)).card =
      ((rMasks N r).filter (fun R => g R = true)).card := by
  refine Finset.card_bij (fun R _ => R.val) ?_ ?_ ?_
  · intro R hR
    exact Finset.mem_filter.mpr ⟨R.property, (Finset.mem_filter.mp hR).2⟩
  · intro R _ R' _ h
    exact Subtype.ext h
  · intro R hR
    obtain ⟨hr, hg⟩ := Finset.mem_filter.mp hR
    exact ⟨⟨R, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩


private theorem count_accept_masks {N r p : ℕ} (f : (Fin N → Bool) → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hC : ∀ x : Fin N → Bool,
      ((supportMask x).card < p → C.eval (List.ofFn x) = false) ∧
      ((supportMask x).card = p → C.eval (List.ofFn x) = f x) ∧
      (p < (supportMask x).card → C.eval (List.ofFn x) = true))
    (x : Fin N → Bool) :
    ((rMasks N r).filter (fun R => C.eval (List.ofFn (maskedInput x R)) = true)).card =
      ((rMasks N r).filter (fun R => p < (R ∩ supportMask x).card)).card +
      ((rMasks N r).filter (fun R =>
        (R ∩ supportMask x).card = p ∧ f (maskedInput x R) = true)).card := by
  have hiff (R : Finset (Fin N)) : C.eval (List.ofFn (maskedInput x R)) = true ↔
      p < (R ∩ supportMask x).card ∨
        (R ∩ supportMask x).card = p ∧ f (maskedInput x R) = true := by
    obtain ⟨h₀, h₁, h₂⟩ := hC (maskedInput x R)
    rw [masked_support] at h₀ h₁ h₂
    rcases lt_trichotomy (R ∩ supportMask x).card p with h | h | h
    · rw [h₀ h]
      simp [Nat.not_lt_of_ge h.le, h.ne]
    · rw [h₁ h, h]
      simp
    · rw [h₂ h]
      simp [h]
  have heq : (rMasks N r).filter (fun R => C.eval (List.ofFn (maskedInput x R)) = true) =
      (rMasks N r).filter (fun R => p < (R ∩ supportMask x).card ∨
        (R ∩ supportMask x).card = p ∧ f (maskedInput x R) = true) := by
    ext R
    simp only [Finset.mem_filter, hiff]
  rw [heq, Finset.filter_or, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun R h₁ h₂ => ?_
  have hgt := (Finset.mem_filter.mp h₁).2
  have heq' := (Finset.mem_filter.mp h₂).2.1
  omega

private theorem rMasks_filter_eq {N r : ℕ} (q : Finset (Fin N) → Prop) [DecidablePred q] :
    (rMasks N r).filter q = (univ : Finset (Finset (Fin N))).filter
      (fun R => R.card = r ∧ q R) := by
  ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rMasks]

private theorem masked_support_card {N : ℕ} (x : Fin N → Bool) (R : Finset (Fin N)) :
    (R ∩ supportMask x).card = (univ.filter (fun i => x i = true ∧ i ∈ R)).card := by
  congr 1
  ext i
  simp [supportMask, and_comm]

private def upperCount (N r p k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ioc p r, Nat.choose k j * Nat.choose (N - k) (r - j)

private def exactCount (N r p k : ℕ) : ℕ :=
  Nat.choose k p * Nat.choose (N - k) (r - p)

private theorem high_support_upper {N r p k : ℕ} (Q : Finset (Fin N)) (hk : Q.card ≤ k)
    (hkN : k ≤ N) :
    ((rMasks N r).filter (fun R => p < (R ∩ Q).card)).card ≤ upperCount N r p k := by
  have h : k - Q.card ≤ ((univ : Finset (Fin N)) \ Q).card := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
    omega
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq h
  have hdisj : Disjoint Q P := Finset.disjoint_left.mpr fun i hi hi' =>
    (Finset.mem_sdiff.mp (hP hi')).2 hi
  have hcard : (Q ∪ P).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hPc]
    omega
  have hfilter : (rMasks N r).filter (fun R => p < (R ∩ Q).card) ⊆
      (rMasks N r).filter (fun R => p < (R ∩ (Q ∪ P)).card) := by
    intro R hR
    obtain ⟨hRm, hRgt⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hRm, hRgt.trans_le (hits_subset Finset.subset_union_left R)⟩
  have hle := Finset.card_le_card hfilter
  rw [highHit_card (Q ∪ P), hcard] at hle
  exact hle

private theorem weighted_support_lower {N r p k a b : ℕ} (Q : Finset (Fin N))
    (hk : k ≤ Q.card) (hp : p ≤ r) (hab : a ≤ b) :
    b * upperCount N r p k + a * exactCount N r p k ≤
      b * ((rMasks N r).filter (fun R => p < (R ∩ Q).card)).card +
      a * ((rMasks N r).filter (fun R => (R ∩ Q).card = p)).card := by
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hk
  have hle := sum_maskPayoff_mono (N := N) (r := r) (p := p) hab hP
  rw [sum_maskPayoff, sum_maskPayoff, highHit_card P, exactHit_card P r p hp, hPc] at hle
  exact hle

section Band

variable {N r p : ℕ}
variable (f : (Fin N → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
variable (hC : ∀ x : Fin N → Bool,
  ((supportMask x).card < p → C.eval (List.ofFn x) = false) ∧
  ((supportMask x).card = p → C.eval (List.ofFn x) = f x) ∧
  (p < (supportMask x).card → C.eval (List.ofFn x) = true))

private def acceptsMask {N : ℕ} (C : PEqualNP.CircuitLowerBounds.Circuit)
    (x : Fin N → Bool) (R : Finset (Fin N)) : Bool :=
  C.eval (List.ofFn (maskedInput x R))

include hC

private theorem band_acceptance_no {k b : ℕ} {x : Fin N → Bool}
    (hf : ∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hx : f x = false) (hk : (supportMask x).card ≤ k) (hkN : k ≤ N) :
    b * ((univ : Finset ↥(rMasks N r)).filter (fun R => acceptsMask C x R.val = true)).card ≤
      b * upperCount N r p k := by
  rw [card_rMasks_subtype_filter (acceptsMask C x)]
  change b * ((rMasks N r).filter (fun R => C.eval (List.ofFn (maskedInput x R)) = true)).card ≤ _
  rw [count_accept_masks f C hC x]
  have hempty : (rMasks N r).filter (fun R =>
      (R ∩ supportMask x).card = p ∧ f (maskedInput x R) = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro R hR
    have haccept := (Finset.mem_filter.mp hR).2.2
    have hmono : ∀ i, maskedInput x R i = true → x i = true := by
      intro i hi
      have hh : x i = true ∧ decide (i ∈ R) = true := by
        simpa only [maskedInput, Bool.and_eq_true] using hi
      exact hh.1
    have := hf (maskedInput x R) x hmono haccept
    simp [hx] at this
  rw [hempty, Finset.card_empty, Nat.add_zero]
  exact Nat.mul_le_mul_left b (high_support_upper (supportMask x) hk hkN)

private theorem band_acceptance_yes {k a b : ℕ} {x : Fin N → Bool}
    (hp : p ≤ r) (hab : a ≤ b) (hk : k ≤ (supportMask x).card)
    (hq : a * (univ.filter (fun R : Finset (Fin N) => R.card = r ∧
           (univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = p)).card ≤
          b * (univ.filter (fun R : Finset (Fin N) => R.card = r ∧
           (univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = p ∧
           f (fun i => x i && decide (i ∈ R)) = true)).card) :
    b * upperCount N r p k + a * exactCount N r p k ≤
      b * ((univ : Finset ↥(rMasks N r)).filter (fun R => acceptsMask C x R.val = true)).card := by
  rw [card_rMasks_subtype_filter (acceptsMask C x)]
  change _ ≤ b * ((rMasks N r).filter (fun R => C.eval (List.ofFn (maskedInput x R)) = true)).card
  rw [count_accept_masks f C hC x, Nat.mul_add]
  have hq' : a * ((rMasks N r).filter (fun R => (R ∩ supportMask x).card = p)).card ≤
        b * ((rMasks N r).filter (fun R =>
          (R ∩ supportMask x).card = p ∧ f (maskedInput x R) = true)).card := by
    have hm (R : Finset (Fin N)) : maskedInput x R = (fun i => x i && decide (i ∈ R)) := rfl
    simpa only [rMasks_filter_eq, masked_support_card, hm] using hq
  exact (weighted_support_lower (supportMask x) hk hp hab).trans (Nat.add_le_add_left hq' _)

end Band


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The fold argument for initial segments and binary-gate emission adapt PulseList and FiniteGateBank
-- from lean/PEqualNP/Outside/L_lib_1409.lean at 2542bc09172b9a850f785b3b7cd46f5951b959b9.
-- Here the inputs have no extra wires; two empty-input gates supply the constants.
private def thresholdRun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w

private theorem thresholdRunAppend (a b : List Gate) (w : List Bool) :
    thresholdRun (a ++ b) w = thresholdRun b (thresholdRun a w) := by
  simp only [thresholdRun, List.foldl_append]

private theorem thresholdRunSingleton (a : Gate) (w : List Bool) :
    thresholdRun [a] w = w ++ [a.op.eval (a.inputs.map fun i => w.getD i false)] := rfl

private theorem thresholdRunPrefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, thresholdRun gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [thresholdRun]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [show g :: gs = [g] ++ gs from rfl, thresholdRunAppend, thresholdRunSingleton, ht]
    simp

private theorem thresholdRunLength (gs : List Gate) (w : List Bool) :
    (thresholdRun gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := thresholdRunPrefix gs w
  rw [ht, List.length_append, hl]

private theorem thresholdRunGet (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (thresholdRun gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := thresholdRunPrefix gs w
  rw [ht, List.getD_append _ _ _ _ hi]

private abbrev thresholdWire {N : ℕ} (g : List Gate) (x : Fin N → Bool) (i : ℕ) : Bool :=
  (thresholdRun g (List.ofFn x)).getD i false

private abbrev thresholdGood (g : List Gate) : Prop := Monotone2 ⟨g, 0⟩

private def thresholdHas {N : ℕ} (g : List Gate) (f : (Fin N → Bool) → Bool) : Prop :=
  ∃ i, i < N + g.length ∧ ∀ x, thresholdWire g x i = f x

private theorem thresholdExtend {N : ℕ} {g h : List Gate} (p : g <+: h) {i : ℕ}
    (hi : i < N + g.length) (x : Fin N → Bool) : thresholdWire h x i = thresholdWire g x i := by
  obtain ⟨s, rfl⟩ := p
  change (thresholdRun (g ++ s) (List.ofFn x)).getD i false = _
  rw [thresholdRunAppend]
  exact thresholdRunGet s _ i (by rw [thresholdRunLength, List.length_ofFn]; exact hi)

private theorem thresholdHasLift {N : ℕ} {g h : List Gate} {f : (Fin N → Bool) → Bool}
    (p : g <+: h) (hf : thresholdHas g f) : thresholdHas h f := by
  obtain ⟨i, hi, eq⟩ := hf
  refine ⟨i, ?_, fun x => (thresholdExtend p hi x).trans (eq x)⟩
  obtain ⟨s, rfl⟩ := p
  simp only [List.length_append]
  omega

private theorem thresholdHasCongr {N : ℕ} {g : List Gate} {f q : (Fin N → Bool) → Bool}
    (hf : thresholdHas g f) (eq : ∀ x, f x = q x) : thresholdHas g q := by
  obtain ⟨i, hi, ev⟩ := hf
  exact ⟨i, hi, fun x => (ev x).trans (eq x)⟩

private theorem thresholdSnocGood {g : List Gate} (hg : thresholdGood g) (a : Gate)
    (ha : a.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ a.inputs.length ≤ 2) :
    thresholdGood (g ++ [a]) := by
  intro b hb
  change b ∈ g ++ [a] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hg b hb
  · simpa only [List.mem_singleton.mp hb] using ha

private theorem thresholdSnocValue {N : ℕ} (g : List Gate) (a : Gate) (x : Fin N → Bool) :
    thresholdWire (g ++ [a]) x (N + g.length) =
      a.op.eval (a.inputs.map (thresholdWire g x)) := by
  have hlen : (thresholdRun g (List.ofFn x)).length = N + g.length := by
    rw [thresholdRunLength, List.length_ofFn]
  change (thresholdRun (g ++ [a]) (List.ofFn x)).getD (N + g.length) false = _
  rw [thresholdRunAppend, thresholdRunSingleton, ← hlen]
  simp
  have hw : (fun i : ℕ => ((thresholdRun g (List.ofFn x))[i]?).getD false) =
      thresholdWire g x := by
    funext i
    change _ = (thresholdRun g (List.ofFn x)).getD i false
    rw [List.getD_eq_getElem?_getD]
  rw [hw]

private theorem thresholdBinary {N : ℕ} {g : List Gate} (hg : thresholdGood g)
    {f q : (Fin N → Bool) → Bool} (hf : thresholdHas g f) (hq : thresholdHas g q)
    (useAnd : Bool) :
    ∃ h, thresholdGood h ∧ g <+: h ∧ h.length = g.length + 1 ∧
      thresholdHas h (fun x => if useAnd then f x && q x else f x || q x) := by
  obtain ⟨i, _, hf⟩ := hf
  obtain ⟨j, _, hq⟩ := hq
  let gate : Gate := ⟨if useAnd then .and else .or, [i, j]⟩
  refine ⟨g ++ [gate], thresholdSnocGood hg gate (by cases useAnd <;> simp [gate]),
    ⟨[gate], rfl⟩, by simp, N + g.length, by simp, fun x => ?_⟩
  rw [thresholdSnocValue]
  have hi := hf x
  have hj := hq x
  simp [thresholdWire] at hi hj
  cases useAnd <;> simp [gate, GateOp.eval, hi, hj]

private def thresholdConstants : List Gate := [⟨.or, []⟩, ⟨.and, []⟩]

private theorem thresholdConstantsGood : thresholdGood thresholdConstants := by
  intro g hg
  change g ∈ thresholdConstants at hg
  simp only [thresholdConstants, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

private theorem thresholdConstantValues (w : List Bool) :
    thresholdRun thresholdConstants w = w ++ [false, true] := by
  change (w ++ [false]) ++ [true] = w ++ [false, true]
  rw [List.append_assoc]
  rfl

private theorem thresholdFalse (N : ℕ) : thresholdHas thresholdConstants (fun _ : Fin N → Bool => false) := by
  refine ⟨N, by simp [thresholdConstants], fun x => ?_⟩
  change (thresholdRun thresholdConstants (List.ofFn x)).getD N false = false
  rw [thresholdConstantValues, List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem thresholdTrue (N : ℕ) : thresholdHas thresholdConstants (fun _ : Fin N → Bool => true) := by
  refine ⟨N + 1, by simp [thresholdConstants], fun x => ?_⟩
  change (thresholdRun thresholdConstants (List.ofFn x)).getD (N + 1) false = true
  rw [thresholdConstantValues, List.getD_append_right _ _ _ _ (by simp)]
  simp

private theorem thresholdGetOfFn {N : ℕ} (x : Fin N → Bool) (j : ℕ) :
    (List.ofFn x).getD j false = if hj : j < N then x ⟨j, hj⟩ else false := by
  by_cases hj : j < N <;> simp [List.getD_eq_getElem?_getD, hj]

-- The current wire map includes an entry for every index, including forward wires. Appending
-- one gate overrides exactly the entry for the wire that has just become available.
set_option maxHeartbeats 1000000 in
private theorem thresholdCopySim {N : ℕ} (l : List Gate) (out : ℕ)
    (mono : thresholdGood l) :
    ∀ (g : List Gate), thresholdGood g → ∀ (k : ℕ) (V : (Fin N → Bool) → List Bool)
      (mapWire : ℕ → ℕ), (∀ x, (V x).length = k) →
      (∀ j, mapWire j < N + g.length) →
      (∀ x j, thresholdWire g x (mapWire j) = (V x).getD j false) →
      ∃ h, thresholdGood h ∧ g <+: h ∧ h.length = g.length + l.length ∧
        thresholdHas h (fun x => (thresholdRun l (V x)).getD out false) := by
  induction l with
  | nil =>
    intro g hg k V mapWire length live eval
    exact ⟨g, hg, List.prefix_rfl, by simp, mapWire out, live out, fun x => eval x out⟩
  | cons a l ih =>
    intro g hg k V mapWire length live eval
    let gate : Gate := ⟨a.op, a.inputs.map mapWire⟩
    let next := g ++ [gate]
    let V' (x : Fin N → Bool) := V x ++ [a.op.eval (a.inputs.map fun j => (V x).getD j false)]
    let map' (j : ℕ) := if j = k then N + g.length else mapWire j
    have p : g <+: next := ⟨[gate], rfl⟩
    have hn : thresholdGood next := by
      have ha := mono a (by simp)
      exact thresholdSnocGood hg gate ⟨ha.1, by simpa [gate] using ha.2⟩
    have len' (x : Fin N → Bool) : (V' x).length = k + 1 := by simp [V', length]
    have live' (j : ℕ) : map' j < N + next.length := by
      have := live j
      simp only [map', next, List.length_append, List.length_singleton]
      split <;> omega
    have eval' (x : Fin N → Bool) (j : ℕ) :
        thresholdWire next x (map' j) = (V' x).getD j false := by
      by_cases hnew : j = k
      · subst j
        simp only [map', ite_eq_left (show k = k from rfl), next, thresholdSnocValue, gate,
          List.map_map, Function.comp_def, eval]
        dsimp only [V']
        rw [← length x]
        simp
      · have hold : (V' x).getD j false = (V x).getD j false := by
          by_cases hj : j < k
          · exact List.getD_append _ _ _ _ (by rwa [length x])
          · have hge : (V x).length ≤ j := by rw [length x]; omega
            have hgone : (V' x).length ≤ j := by rw [len' x]; omega
            exact (List.getD_eq_default _ _ hgone).trans (List.getD_eq_default _ _ hge).symm
        rw [show map' j = mapWire j by simp [map', hnew], thresholdExtend p (live j), eval, hold]
    obtain ⟨h, hh, ext, sz, ans⟩ := ih (fun b hb => mono b (List.mem_cons_of_mem _ hb)) next hn
      (k + 1) V' map' len' live' eval'
    refine ⟨h, hh, p.trans ext, ?_, ans⟩
    simp only [next, List.length_append, List.length_cons, List.length_nil] at sz ⊢
    omega

private def thresholdMasked {N : ℕ} (C : Circuit) (R : Finset (Fin N)) (x : Fin N → Bool) : Bool :=
  C.eval (List.ofFn (fun i => x i && decide (i ∈ R)))

private theorem thresholdCopy {N : ℕ} (C : Circuit) (mono : Monotone2 C) (R : Finset (Fin N))
    {g : List Gate} (hg : thresholdGood g) (zero : thresholdHas g (fun _ : Fin N → Bool => false)) :
    ∃ h, thresholdGood h ∧ g <+: h ∧ h.length = g.length + C.size ∧
      thresholdHas h (thresholdMasked C R) := by
  obtain ⟨z, hz, evz⟩ := zero
  let mapWire (j : ℕ) := if hj : j < N then if (⟨j, hj⟩ : Fin N) ∈ R then j else z else z
  let V (x : Fin N → Bool) := List.ofFn (fun i => x i && decide (i ∈ R))
  refine thresholdCopySim C.gates C.output mono g hg N V mapWire (fun x => by simp [V]) ?_ ?_
  · intro j
    by_cases hj : j < N
    · by_cases hm : (⟨j, hj⟩ : Fin N) ∈ R
      · simp only [mapWire, dite_eq_left hj, ite_eq_left hm]; omega
      · simpa only [mapWire, dite_eq_left hj, ite_eq_right hm] using hz
    · simpa only [mapWire, dite_eq_right hj] using hz
  · intro x j
    change thresholdWire g x (mapWire j) = (List.ofFn (fun i => x i && decide (i ∈ R))).getD j false
    rw [thresholdGetOfFn]
    by_cases hj : j < N
    · by_cases hm : (⟨j, hj⟩ : Fin N) ∈ R
      · change (thresholdRun g (List.ofFn x)).getD (mapWire j) false = _
        rw [show mapWire j = j by simp [mapWire, hj, hm],
          thresholdRunGet _ _ _ (by simpa using hj), thresholdGetOfFn]
        simp [hj, hm]
      · simpa [mapWire, hj, hm, thresholdWire] using evz x
    · simpa [mapWire, hj, thresholdWire] using evz x

private theorem thresholdBatch {N : ℕ} {g : List Gate} (hg : thresholdGood g)
    (f : ℕ → (Fin N → Bool) → Bool) (s : Finset ℕ)
    (build : ∀ j ∈ s, ∀ h : List Gate, thresholdGood h → g <+: h →
      ∃ h', thresholdGood h' ∧ h <+: h' ∧ h'.length ≤ h.length + 2 ∧ thresholdHas h' (f j)) :
    ∃ h, thresholdGood h ∧ g <+: h ∧ h.length ≤ g.length + 2 * s.card ∧
      ∀ j ∈ s, thresholdHas h (f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, List.prefix_rfl, by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨h, hh, ext, len, old⟩ := ih (fun k hk => build k (Finset.mem_insert_of_mem hk))
    obtain ⟨h', hh', ext', len', new⟩ := build j (Finset.mem_insert_self j s) h hh ext
    refine ⟨h', hh', ext.trans ext', ?_, fun k hk => ?_⟩
    · rw [Finset.card_insert_of_notMem hj]; omega
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · exact new
      · exact thresholdHasLift ext' (old k hk)

private def thresholdCount {N T : ℕ} (f : Fin T → (Fin N → Bool) → Bool)
    (s : Finset (Fin T)) (x : Fin N → Bool) : ℕ :=
  (s.filter (fun t => f t x = true)).card

private def thresholdCut {N T : ℕ} (f : Fin T → (Fin N → Bool) → Bool)
    (s : Finset (Fin T)) (k : ℕ) (x : Fin N → Bool) : Bool :=
  decide (k ≤ thresholdCount f s x)

private theorem thresholdCountInsert {N T : ℕ} (f : Fin T → (Fin N → Bool) → Bool)
    {i : Fin T} {s : Finset (Fin T)} (hi : i ∉ s) (x : Fin N → Bool) :
    thresholdCount f (insert i s) x = thresholdCount f s x + if f i x = true then 1 else 0 := by
  unfold thresholdCount
  rw [Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)]
  · simp

private theorem thresholdCutInsert {N T : ℕ} (f : Fin T → (Fin N → Bool) → Bool)
    {i : Fin T} {s : Finset (Fin T)} (hi : i ∉ s) (k : ℕ) (x : Fin N → Bool) :
    ((f i x && thresholdCut f s k x) || thresholdCut f s (k + 1) x) =
      thresholdCut f (insert i s) (k + 1) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, thresholdCut,
    decide_eq_true_eq, thresholdCountInsert f hi x]
  by_cases hv : f i x = true <;> simp [hv]; omega

set_option maxHeartbeats 1000000 in
private theorem thresholdCompileAux {N T : ℕ} (C : Circuit) (mono : Monotone2 C)
    (R : Fin T → Finset (Fin N)) (s : Finset (Fin T)) :
    ∃ g, thresholdGood g ∧ thresholdConstants <+: g ∧ g.length ≤ s.card * (C.size + 2 * T) + 2 ∧
      ∀ j ∈ Finset.range T, thresholdHas g (thresholdCut (fun t => thresholdMasked C (R t)) s (j + 1)) := by
  let f := fun t => thresholdMasked C (R t)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨thresholdConstants, thresholdConstantsGood, List.prefix_rfl, by simp [thresholdConstants],
      fun j _ => thresholdHasCongr (thresholdFalse N) ?_⟩
    intro x
    simp [thresholdCut, thresholdCount]
  | @insert i s hi ih =>
    obtain ⟨g, hg, base, len, old⟩ := ih
    obtain ⟨g₀, hg₀, ext₀, len₀, input⟩ := thresholdCopy C mono (R i) hg
      (thresholdHasLift base (thresholdFalse N))
    have build (j : ℕ) (hj : j ∈ Finset.range T) (h : List Gate) (hh : thresholdGood h)
        (p : g₀ <+: h) :
        ∃ h', thresholdGood h' ∧ h <+: h' ∧ h'.length ≤ h.length + 2 ∧
          thresholdHas h' (thresholdCut f (insert i s) (j + 1)) := by
      have prev : thresholdHas h (thresholdCut f s j) := by
        cases j with
        | zero =>
          exact thresholdHasCongr (thresholdHasLift (base.trans (ext₀.trans p)) (thresholdTrue N))
            (fun x => by simp [thresholdCut])
        | succ j =>
          exact thresholdHasLift (ext₀.trans p) (old j (Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hj; omega)))
      obtain ⟨h₁, hg₁, p₁, l₁, andCell⟩ := thresholdBinary hh (thresholdHasLift p input) prev true
      have andCell' : thresholdHas h₁ (fun x => f i x && thresholdCut f s j x) := by
        simpa using andCell
      obtain ⟨h₂, hg₂, p₂, l₂, orCell⟩ := thresholdBinary hg₁ andCell'
        (thresholdHasLift (ext₀.trans (p.trans p₁)) (old j hj)) false
      refine ⟨h₂, hg₂, p₁.trans p₂, by omega, thresholdHasCongr orCell ?_⟩
      intro x
      simpa using thresholdCutInsert f hi j x
    obtain ⟨h, hh, ext, len', result⟩ := thresholdBatch hg₀ _ (Finset.range T) build
    refine ⟨h, hh, base.trans (ext₀.trans ext), ?_, result⟩
    simp only [Finset.card_range] at len'
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    omega

/-- Compile all masked copies followed by their running cardinality thresholds. -/
theorem compileMaskedThreshold {N T S : ℕ} (C : Circuit) (R : Fin T → Finset (Fin N)) (τ : ℕ)
    (mono : Monotone2 C) (hC : C.size ≤ S) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ T * S + 2 * T ^ 2 + 2 ∧
      ∀ x : Fin N → Bool, (M.eval (List.ofFn x) = true ↔
        τ ≤ (Finset.univ.filter (fun t : Fin T =>
          C.eval (List.ofFn (fun i => x i && decide (i ∈ R t))) = true)).card) := by
  let f := fun t => thresholdMasked C (R t)
  obtain ⟨g, hg, base, len, table⟩ := thresholdCompileAux C mono R Finset.univ
  have chooseOut : thresholdHas g (thresholdCut f Finset.univ τ) := by
    by_cases hzero : τ = 0
    · subst τ
      exact thresholdHasCongr (thresholdHasLift base (thresholdTrue N)) (fun x => by simp [thresholdCut])
    by_cases ht : τ ≤ T
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      exact table k (Finset.mem_range.mpr (by omega))
    · refine thresholdHasCongr (thresholdHasLift base (thresholdFalse N)) (fun x => ?_)
      have bound : thresholdCount f Finset.univ x ≤ T := by
        unfold thresholdCount
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
      simp [thresholdCut, show ¬ τ ≤ thresholdCount f Finset.univ x by omega]
  obtain ⟨out, _, eq⟩ := chooseOut
  refine ⟨⟨g, out⟩, hg, ?_, fun x => ?_⟩
  · change g.length ≤ _
    simp only [Finset.card_univ, Fintype.card_fin] at len
    calc
      g.length ≤ T * (C.size + 2 * T) + 2 := len
      _ ≤ T * (S + 2 * T) + 2 := Nat.add_le_add_right
        (Nat.mul_le_mul_left T (Nat.add_le_add_right hC _)) _
      _ = T * S + 2 * T ^ 2 + 2 := by ring
  · change thresholdWire g x out = true ↔ _
    rw [eq x]
    simp only [thresholdCut, decide_eq_true_eq, thresholdCount, f, thresholdMasked]


section UniformSampling

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

private theorem sampleThreshold_exp_le (N : ℕ) :
    Real.exp (-((N : ℝ) + 2)) ≤ (1 / 2 : ℝ) ^ (N + 2) := by
  have hhalf : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, ← one_div (Real.exp 1), div_le_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_two]
  calc
    _ = Real.exp ((↑(N + 2) : ℝ) * (-1)) := by congr 1; push_cast; ring
    _ = Real.exp (-1) ^ (N + 2) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hhalf _

private theorem sampleThreshold {α : Type*} [Fintype α] [Nonempty α]
    (T N b Δ l u : ℕ) (hb : 0 < b) (hgap : u + Δ ≤ l)
    (hbudget : 8 * (N + 2) * (b * Fintype.card α) ^ 2 ≤ T * Δ ^ 2)
    (g : (Fin N → Bool) → α → Bool) (yes no : (Fin N → Bool) → Prop)
    (hno : ∀ x, no x → b * (Finset.univ.filter (fun a => g x a = true)).card ≤ u)
    (hyes : ∀ x, yes x → l ≤ b * (Finset.univ.filter (fun a => g x a = true)).card) :
    ∃ R : Fin T → α, ∃ τ : ℕ,
      (∀ x, no x → (Finset.univ.filter (fun t => g x (R t) = true)).card < τ) ∧
      (∀ x, yes x → τ ≤ (Finset.univ.filter (fun t => g x (R t) = true)).card) := by
  classical
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let ν : Measure α := uniformOn (Set.univ : Set α)
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let μ : Measure (Fin T → α) := Measure.pi (fun _ : Fin T => ν)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let population (x : Fin N → Bool) := (Finset.univ.filter (fun a => g x a = true)).card
  let empirical (x : Fin N → Bool) (R : Fin T → α) :=
    (Finset.univ.filter (fun t => g x (R t) = true)).card
  let Y (x : Fin N → Bool) (a : α) : ℝ := if g x a = true then 1 else 0
  let p (x : Fin N → Bool) : ℝ := (population x : ℝ) / (Fintype.card α : ℝ)
  let B : ℝ := (b : ℝ) * (Fintype.card α : ℝ)
  have hcard : 0 < Fintype.card α := Fintype.card_pos
  have hleft : 0 < 8 * (N + 2) * (b * Fintype.card α) ^ 2 := by positivity
  have hright := hleft.trans_le hbudget
  have hT : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at hright)
  have hΔ : 0 < Δ := Nat.pos_of_ne_zero (by rintro rfl; simp at hright)
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hB : 0 < B := by dsimp [B]; positivity
  let ε : ℝ := (T : ℝ) * (Δ : ℝ) / (4 * B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbudget' : 8 * ((N : ℝ) + 2) * B ^ 2 ≤ (T : ℝ) * (Δ : ℝ) ^ 2 := by
    dsimp [B]
    exact_mod_cast hbudget
  have hexponent : -ε ^ 2 / (2 * ((T : ℝ) / 4)) ≤ -((N : ℝ) + 2) := by
    calc
      _ = -((T : ℝ) * (Δ : ℝ) ^ 2) / (8 * B ^ 2) := by
        dsimp [ε]
        field_simp [hTr.ne', hB.ne'] <;> ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by nlinarith only [hbudget'])
  have hp (x : Fin N → Bool) : (∫ a, Y x a ∂ν) = p x := by
    let A : Finset α := Finset.univ.filter (fun a => g x a = true)
    have hY : Y x = (A : Set α).indicator (1 : α → ℝ) := by
      funext a
      simp [A, Y, Set.indicator_apply]
    rw [hY, integral_indicator_one A.measurableSet]
    change (uniformOn (Set.univ : Set α)).real (A : Set α) = (A.card : ℝ) / (Fintype.card α : ℝ)
    rw [Measure.real, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div] <;> simp
  let Z (x : Fin N → Bool) (t : Fin T) (R : Fin T → α) : ℝ := Y x (R t) - p x
  let badUp (x : Fin N → Bool) : Set (Fin T → α) := {R | ε ≤ ∑ t, Z x t R}
  let badDown (x : Fin N → Bool) : Set (Fin T → α) := {R | ε ≤ ∑ t, -Z x t R}
  let bad (x : Fin N → Bool) := badUp x ∪ badDown x
  have hvar : (↑(∑ _t : Fin T, (1 / 2 : ℝ≥0) ^ 2) : ℝ) = (T : ℝ) / 4 := by
    simp [Finset.sum_const, nsmul_eq_mul] <;> ring
  have hbad (x : Fin N → Bool) : μ.real (bad x) ≤ 2 * ((1 / 2 : ℝ) ^ (N + 2)) := by
    have hbase : HasSubgaussianMGF (fun a => Y x a - p x) ((1 / 2 : ℝ≥0) ^ 2) ν := by
      have hYmem : ∀ᵐ a ∂ν, Y x a ∈ Set.Icc (0 : ℝ) 1 := by
        apply ae_of_all
        intro a
        simp only [Y, Set.mem_Icc]
        split_ifs <;> norm_num
      simpa only [hp x, sub_zero, nnNorm_one] using
        (hasSubgaussianMGF_of_mem_Icc (measurable_of_countable (Y x)).aemeasurable hYmem)
    have hind : iIndepFun (Z x) μ :=
      iIndepFun_pi (X := fun (_ : Fin T) a => Y x a - p x)
        (μ := fun _ => ν) (fun _ => (measurable_of_countable _).aemeasurable)
    have hind' : iIndepFun (fun t R => -Z x t R) μ :=
      iIndepFun_pi (X := fun (_ : Fin T) a => -(Y x a - p x))
        (μ := fun _ => ν) (fun _ => (measurable_of_countable _).aemeasurable)
    have hsub (t : Fin T) : HasSubgaussianMGF (Z x t) ((1 / 2 : ℝ≥0) ^ 2) μ := by
      have hm := measurePreserving_eval (fun _ : Fin T => ν) t
      apply HasSubgaussianMGF.of_map (X := fun a => Y x a - p x) hm.measurable.aemeasurable
      rw [hm.map_eq]
      exact hbase
    have hsub' (t : Fin T) : HasSubgaussianMGF (fun R => -Z x t R) ((1 / 2 : ℝ≥0) ^ 2) μ :=
      (hsub t).neg
    have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
      (s := (Finset.univ : Finset (Fin T))) (fun t _ => hsub t) hε.le
    have hdown := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind'
      (s := (Finset.univ : Finset (Fin T))) (fun t _ => hsub' t) hε.le
    rw [hvar] at hup hdown
    have htail := (Real.exp_le_exp.mpr hexponent).trans (sampleThreshold_exp_le N)
    exact (measureReal_union_le (badUp x) (badDown x)).trans
      ((add_le_add (hup.trans htail) (hdown.trans htail)).trans_eq (by ring))
  have hsum : (∑ _x : Fin N → Bool, (2 * ((1 / 2 : ℝ) ^ (N + 2)))) = 1 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add]
    calc
      _ = ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) * (2 * (1 / 2 : ℝ) ^ 2) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hbadAll : μ.real (⋃ x, bad x) < 1 := by
    calc
      _ ≤ ∑ x, μ.real (bad x) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _x : Fin N → Bool, (2 * ((1 / 2 : ℝ) ^ (N + 2))) :=
        Finset.sum_le_sum (fun x _ => hbad x)
      _ = 1 / 2 := hsum
      _ < 1 := by norm_num
  obtain ⟨R, hR⟩ : ∃ R : Fin T → α, R ∉ ⋃ x, bad x := by
    by_contra! hall
    have heq : (⋃ x, bad x) = Set.univ := Set.eq_univ_of_forall hall
    simp [heq, Measure.real] at hbadAll
  have hcenter (x : Fin N → Bool) : (∑ t, Z x t R) = (empirical x R : ℝ) - (T : ℝ) * p x := by
    have hsumY : (∑ t : Fin T, Y x (R t)) = (empirical x R : ℝ) := by
      simp only [Y, empirical, ← Finset.sum_filter]
      simp
    simp only [Z, Finset.sum_sub_distrib, hsumY, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hgood (x : Fin N → Bool) :
      (empirical x R : ℝ) - (T : ℝ) * p x < ε ∧
      (T : ℝ) * p x - (empirical x R : ℝ) < ε := by
    have hx : R ∉ bad x := fun hx => hR (Set.mem_iUnion_of_mem x hx)
    have hu : ¬ ε ≤ ∑ t, Z x t R := fun h => hx (Or.inl h)
    have hd : ¬ ε ≤ ∑ t, -Z x t R := fun h => hx (Or.inr h)
    rw [hcenter] at hu
    rw [Finset.sum_neg_distrib, hcenter, neg_sub] at hd
    exact ⟨lt_of_not_ge hu, lt_of_not_ge hd⟩
  have hnormalized (x : Fin N → Bool) : p x = (b : ℝ) * (population x : ℝ) / B := by
    dsimp [p, B]
    symm
    apply mul_div_mul_left
    positivity
  let mid : ℝ := (T : ℝ) * (u : ℝ) / B + ε
  refine ⟨R, ⌈mid⌉₊, ?_, ?_⟩
  · intro x hx
    have hpop : p x ≤ (u : ℝ) / B := by
      rw [hnormalized]
      apply (div_le_div_iff_of_pos_right hB).2
      exact_mod_cast (hno x hx)
    have hmean := mul_le_mul_of_nonneg_left hpop hTr.le
    change empirical x R < ⌈mid⌉₊
    apply Nat.lt_ceil.2
    change (empirical x R : ℝ) < (T : ℝ) * (u : ℝ) / B + ε
    rw [mul_div_assoc (T : ℝ) (u : ℝ) B]
    have hlt : (empirical x R : ℝ) < (T : ℝ) * p x + ε :=
      (sub_lt_iff_lt_add.mp (hgood x).1).trans_eq (add_comm _ _)
    exact hlt.trans_le (add_le_add hmean le_rfl)
  · intro x hx
    have hpop : ((u : ℝ) + (Δ : ℝ)) / B ≤ p x := by
      rw [hnormalized]
      apply (div_le_div_iff_of_pos_right hB).2
      exact_mod_cast (hgap.trans (hyes x hx))
    have hmean := mul_le_mul_of_nonneg_left hpop hTr.le
    have hsplit : (T : ℝ) * (((u : ℝ) + (Δ : ℝ)) / B) = (T : ℝ) * (u : ℝ) / B + 4 * ε := by
      dsimp [ε]
      field_simp [hB.ne'] <;> ring
    rw [hsplit] at hmean
    change ⌈mid⌉₊ ≤ empirical x R
    apply Nat.ceil_le.2
    dsimp [mid]
    linarith only [hmean, (hgood x).2, hε]

end UniformSampling

end PEqualNP.Outside.L_lib_14283

open PEqualNP.Outside.L_lib_14283

theorem PEqualNP.Outside.L_lib_14283 :
  ∀ (N m W r m_p S a b T Δ : ℕ) (f : (Fin N → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
    m + W ≤ N →
    r ≤ N →
    m_p ≤ m →
    m_p ≤ r →
    0 < b →
    a ≤ b →
    (∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true) →
    PEqualNP.MetaComplexity.Monotone2 C →
    C.size ≤ S →
    (∀ x : Fin N → Bool,
      ((Finset.univ.filter (fun i : Fin N => x i = true)).card < m_p → C.eval (List.ofFn x) = false) ∧
      ((Finset.univ.filter (fun i : Fin N => x i = true)).card = m_p → C.eval (List.ofFn x) = f x) ∧
      (m_p < (Finset.univ.filter (fun i : Fin N => x i = true)).card → C.eval (List.ofFn x) = true)) →
    b * (∑ j ∈ Finset.Ioc m_p r, Nat.choose (m + W) j * Nat.choose (N - (m + W)) (r - j)) + Δ ≤
      b * (∑ j ∈ Finset.Ioc m_p r, Nat.choose m j * Nat.choose (N - m) (r - j)) + a * (Nat.choose m m_p * Nat.choose (N - m) (r - m_p)) →
    8 * (N + 2) * (b * Nat.choose N r) ^ 2 ≤ T * Δ ^ 2 →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ T * S + 2 * T ^ 2 + 2 ∧
      (∀ y : Fin N → Bool,
        m ≤ (Finset.univ.filter (fun i : Fin N => y i = true)).card →
        (Finset.univ.filter (fun i : Fin N => y i = true)).card ≤ m + W →
        f y = false →
        M.eval (List.ofFn y) = false) ∧
      (∀ x : Fin N → Bool,
        m ≤ (Finset.univ.filter (fun i : Fin N => x i = true)).card →
        (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ m + W →
        f x = true →
        a * (Finset.univ.filter (fun R : Finset (Fin N) => R.card = r ∧ (Finset.univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = m_p)).card ≤
          b * (Finset.univ.filter (fun R : Finset (Fin N) => R.card = r ∧ (Finset.univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = m_p ∧ f (fun i => x i && decide (i ∈ R)) = true)).card →
        M.eval (List.ofFn x) = true) := by
  classical
  intro N m W r m_p S a b T Δ f C hmW hr _hpm hpr hb hab hf hmono hsize hC hgap hT
  let α := ↥(rMasks N r)
  have hcard : Fintype.card α = Nat.choose N r := (Fintype.card_coe _).trans (rMasks_card N r)
  letI : Nonempty α := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.choose_pos hr)
  let g : (Fin N → Bool) → α → Bool := fun x R => acceptsMask C x R.val
  let no : (Fin N → Bool) → Prop := fun x => (supportMask x).card ≤ m + W ∧ f x = false
  let yes : (Fin N → Bool) → Prop := fun x => m ≤ (supportMask x).card ∧
    a * (Finset.univ.filter (fun R : Finset (Fin N) => R.card = r ∧
      (Finset.univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = m_p)).card ≤
    b * (Finset.univ.filter (fun R : Finset (Fin N) => R.card = r ∧
      (Finset.univ.filter (fun i : Fin N => x i = true ∧ i ∈ R)).card = m_p ∧
        f (fun i => x i && decide (i ∈ R)) = true)).card
  let u := b * upperCount N r m_p (m + W)
  let l := b * upperCount N r m_p m + a * exactCount N r m_p m
  have hT' : 8 * (N + 2) * (b * Fintype.card α) ^ 2 ≤ T * Δ ^ 2 := by
    rw [hcard]
    exact hT
  have hno (x) (hx : no x) :
      b * (Finset.univ.filter (fun R => g x R = true)).card ≤ u :=
    band_acceptance_no f C hC hf hx.2 hx.1 hmW
  have hyes (x) (hx : yes x) :
      l ≤ b * (Finset.univ.filter (fun R => g x R = true)).card :=
    band_acceptance_yes f C hC hpr hab hx.1 hx.2
  obtain ⟨R, τ, hReject, hAccept⟩ := sampleThreshold (α := α) (T := T) (N := N)
    (b := b) (Δ := Δ) (l := l) (u := u) (g := g) (yes := yes) (no := no) hb hgap hT' hno hyes
  obtain ⟨M, hM, hMsize, hEval⟩ := compileMaskedThreshold C (fun t => (R t).val) τ hmono hsize
  refine ⟨M, hM, hMsize, ?_, ?_⟩
  · intro y _hy hy hfy
    have hlt := hReject y ⟨hy, hfy⟩
    cases he : M.eval (List.ofFn y) with
    | false => rfl
    | true => exact False.elim ((not_le_of_gt hlt) ((hEval y).mp he))
  · intro x hx _hx _hfx hqual
    exact (hEval x).mpr (hAccept x ⟨hx, hqual⟩)
