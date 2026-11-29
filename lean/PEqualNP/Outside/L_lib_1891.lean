import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1891

open scoped BigOperators symmDiff
open Finset PEqualNP.MetaComplexity

-- Work with all ambient characters, so Parseval needs no choice of dual quotient basis.
private abbrev Cube (n : ℕ) := Fin n → Bool
private abbrev Freq (n : ℕ) := Finset (Fin n)

private def addv {n : ℕ} (x y : Cube n) : Cube n := fun i => Bool.xor (x i) (y i)

private lemma addv_cancel {n : ℕ} (x y : Cube n) : addv x (addv x y) = y := by
  funext i
  unfold addv
  cases x i <;> cases y i <;> rfl

private noncomputable def sgn (x : Bool) : ℝ := if x = true then -1 else 1

private lemma sgn_xor (x y : Bool) : sgn (Bool.xor x y) = sgn x * sgn y := by
  cases x <;> cases y <;> norm_num [sgn]

private lemma sgn_sq (x : Bool) : sgn x * sgn x = 1 := by
  cases x <;> norm_num [sgn]

private lemma sgn_abs (x : Bool) : |sgn x| = 1 := by
  cases x <;> norm_num [sgn]

private noncomputable def ch {n : ℕ} (S : Freq n) (x : Cube n) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private lemma ch_add {n : ℕ} (S : Freq n) (x y : Cube n) :
    ch S (addv x y) = ch S x * ch S y := by
  simp only [ch, addv, sgn_xor, prod_mul_distrib]

private lemma ch_sq {n : ℕ} (S : Freq n) (x : Cube n) : ch S x * ch S x = 1 := by
  simp only [ch, ← prod_mul_distrib, sgn_sq, prod_const_one]

private lemma ch_abs {n : ℕ} (S : Freq n) (x : Cube n) : |ch S x| = 1 := by
  simp [ch, Finset.abs_prod, sgn_abs]

private lemma ch_empty {n : ℕ} (x : Cube n) : ch ∅ x = 1 := by simp [ch]

private lemma ch_single {n : ℕ} (i : Fin n) (x : Cube n) : ch {i} x = sgn (x i) := by simp [ch]

private lemma ch_symmDiff {n : ℕ} (S T : Freq n) (x : Cube n) :
    ch (S ∆ T) x = ch S x * ch T x := by
  classical
  have hS : ch S x = ch (S ∩ T) x * ch (S \ T) x :=
    (prod_inter_mul_prod_sdiff S T _).symm
  have hT : ch T x = ch (S ∩ T) x * ch (T \ S) x := by
    simpa only [ch, inter_comm T S] using (prod_inter_mul_prod_sdiff T S (fun i => sgn (x i))).symm
  have hd : Disjoint (S \ T) (T \ S) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have he : S ∆ T = (S \ T) ∪ (T \ S) := rfl
  rw [he, show ch ((S \ T) ∪ (T \ S)) x = ch (S \ T) x * ch (T \ S) x from prod_union hd,
    hS, hT]
  calc
    _ = (1 : ℝ) * (ch (S \ T) x * ch (T \ S) x) := by ring
    _ = (ch (S ∩ T) x * ch (S ∩ T) x) * (ch (S \ T) x * ch (T \ S) x) := by rw [ch_sq]
    _ = _ := by ring

private lemma negpow (k : ℕ) : (-1 : ℝ)^k = if k % 2 = 1 then -1 else 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases h : k % 2 = 1
    · have h' : (k + 1) % 2 ≠ 1 := by omega
      norm_num [h, h']
    · have h' : (k + 1) % 2 = 1 := by omega
      norm_num [h, h']

private def par {n : ℕ} (S : Freq n) (x : Cube n) : ℕ :=
  (S.filter (fun i => x i = true)).card % 2

private lemma ch_par {n : ℕ} (S : Freq n) (x : Cube n) :
    ch S x = if par S x = 1 then -1 else 1 := by
  classical
  rw [ch, par]
  simp only [sgn, prod_ite, prod_const, one_pow, mul_one, negpow]

private lemma ch_one {n : ℕ} (S : Freq n) (x : Cube n) : ch S x = 1 ↔ par S x = 0 := by
  rw [ch_par]
  have h : par S x < 2 := Nat.mod_lt _ (by decide)
  by_cases hp : par S x = 1
  · norm_num [hp]
  · have hz : par S x = 0 := by omega
    simp [hp, hz]

private lemma ch_neg_one {n : ℕ} (S : Freq n) (x : Cube n) : ch S x = -1 ↔ par S x = 1 := by
  rw [ch_par]
  by_cases hp : par S x = 1 <;> norm_num [hp]

private def toggle {n : ℕ} (T : Freq n) : Freq n ≃ Freq n where
  toFun S := S ∆ T
  invFun S := S ∆ T
  left_inv S := symmDiff_symmDiff_cancel_right T S
  right_inv S := symmDiff_symmDiff_cancel_right T S

private noncomputable def freqCard (n : ℕ) : ℝ := Fintype.card (Freq n)

private lemma freqCard_pos (n : ℕ) : 0 < freqCard n := by
  unfold freqCard
  exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (Freq n) from ⟨∅⟩))

private lemma orthog {n : ℕ} (x y : Cube n) :
    (∑ S : Freq n, ch S x * ch S y) = if x = y then freqCard n else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [ch_sq, freqCard]
  · have hex : ∃ i, x i ≠ y i := by
      by_contra! ht
      exact h (funext ht)
    obtain ⟨i, hi⟩ := hex
    have hn : sgn (x i) * sgn (y i) = -1 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
    have hs := (toggle ({i} : Freq n)).sum_comp (fun S => ch S x * ch S y)
    change (∑ S : Freq n, ch (S ∆ {i}) x * ch (S ∆ {i}) y) = _ at hs
    have he (S : Freq n) : ch (S ∆ {i}) x * ch (S ∆ {i}) y = -(ch S x * ch S y) := by
      rw [ch_symmDiff, ch_symmDiff, ch_single, ch_single]
      linear_combination ch S x * ch S y * hn
    simp_rw [he, sum_neg_distrib] at hs
    rw [if_neg h]
    linarith

private noncomputable def transform {n : ℕ} (A : Finset (Cube n)) (S : Freq n) : ℝ :=
  ∑ x ∈ A, ch S x

private lemma spectrum_sum {n : ℕ} (A B : Finset (Cube n)) (w : Freq n → ℝ) :
    (∑ S, w S * (transform A S * transform B S)) =
      ∑ x ∈ A, ∑ y ∈ B, ∑ S, w S * (ch S x * ch S y) := by
  unfold transform
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]

private lemma parseval {n : ℕ} (A : Finset (Cube n)) :
    (∑ S : Freq n, transform A S ^ 2) = freqCard n * A.card := by
  classical
  have he : (∑ S : Freq n, transform A S ^ 2) =
      ∑ S : Freq n, (1 : ℝ) * (transform A S * transform A S) := by simp [pow_two]
  rw [he]
  rw [spectrum_sum A A (fun _ => 1)]
  simp only [one_mul, orthog]
  have he (x : Cube n) (hx : x ∈ A) : (∑ y ∈ A, if x = y then freqCard n else 0) = freqCard n := by
    exact (sum_ite_eq A x (fun _ => freqCard n)).trans (if_pos hx)
  rw [sum_congr rfl he]
  simp [mul_comm]

private def Rep {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S T : Freq n) : Prop :=
  (∀ x ∈ H, ch T x = ch S x) ∧ ch T b = ch S b

private lemma rep_self {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S : Freq n) :
    Rep H b S S := ⟨fun _ _ => rfl, rfl⟩

private lemma exists_weight {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S : Freq n) :
    ∃ k : ℕ, ∃ T : Freq n, Rep H b S T ∧ T.card = k :=
  ⟨S.card, S, rep_self H b S, rfl⟩

private noncomputable def weight {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S : Freq n) : ℕ := by
  classical
  exact Nat.find (exists_weight H b S)

private lemma weight_witness {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S : Freq n) :
    ∃ T : Freq n, Rep H b S T ∧ T.card = weight H b S := by
  classical
  exact Nat.find_spec (exists_weight H b S)

private lemma weight_le {n : ℕ} {H : Finset (Cube n)} {b : Cube n} {S T : Freq n}
    (h : Rep H b S T) : weight H b S ≤ T.card := by
  classical
  exact Nat.find_min' (exists_weight H b S) ⟨T, h, rfl⟩

private lemma weight_eq {n : ℕ} {H : Finset (Cube n)} {b : Cube n} {S T : Freq n}
    (h : Rep H b S T) : weight H b S = weight H b T := by
  apply le_antisymm
  · obtain ⟨U, hU, hc⟩ := weight_witness H b T
    rw [← hc]
    exact weight_le ⟨fun x hx => (hU.1 x hx).trans (h.1 x hx), hU.2.trans h.2⟩
  · obtain ⟨U, hU, hc⟩ := weight_witness H b S
    rw [← hc]
    exact weight_le ⟨fun x hx => (hU.1 x hx).trans (h.1 x hx).symm, hU.2.trans h.2.symm⟩

private lemma toggle_card {n : ℕ} (S : Freq n) (i : Fin n) : (S ∆ {i}).card ≤ S.card + 1 := by
  classical
  have hs : S ∆ {i} ⊆ insert i S := by
    intro j hj
    rcases mem_symmDiff.mp hj with h | h
    · exact mem_insert_of_mem h.1
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp h.1))
  exact (card_le_card hs).trans (card_insert_le _ _)

private lemma weight_toggle_le {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S : Freq n) (i : Fin n) :
    weight H b (S ∆ {i}) ≤ weight H b S + 1 := by
  obtain ⟨T, h, hc⟩ := weight_witness H b S
  have hr : Rep H b (S ∆ {i}) (T ∆ {i}) := by
    constructor
    · intro x hx
      rw [ch_symmDiff, ch_symmDiff, h.1 x hx]
    · rw [ch_symmDiff, ch_symmDiff, h.2]
  exact (weight_le hr).trans (by simpa only [hc] using toggle_card T i)

private lemma weight_toggle_abs {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (S : Freq n) (i : Fin n) :
    |(weight H b (S ∆ {i}) : ℝ) - weight H b S| ≤ 1 := by
  have h := weight_toggle_le H b S i
  have h' := weight_toggle_le H b (S ∆ {i}) i
  rw [symmDiff_symmDiff_cancel_right] at h'
  have h₁ : (weight H b (S ∆ {i}) : ℝ) ≤ weight H b S + 1 := by exact_mod_cast h
  have h₂ : (weight H b S : ℝ) ≤ weight H b (S ∆ {i}) + 1 := by exact_mod_cast h'
  rw [abs_le]
  constructor <;> linarith

private noncomputable def multiplier {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (E S : Freq n) : ℝ :=
  (weight H b (S ∆ E) : ℝ) - weight H b S

private lemma multiplier_lip {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (E S : Freq n) (i : Fin n) :
    |multiplier H b E S - multiplier H b E (S ∆ {i})| ≤ 2 := by
  have he : S ∆ ({i} : Freq n) ∆ E = S ∆ E ∆ {i} := by
    rw [symmDiff_assoc, symmDiff_assoc, symmDiff_comm ({i} : Freq n) E]
  have h₁ := abs_le.mp (weight_toggle_abs H b S i)
  have h₂ := abs_le.mp (weight_toggle_abs H b (S ∆ E) i)
  simp only [multiplier, he, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def Separates {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (E : Freq n) : Prop :=
  (∀ x ∈ H, ch E x = 1) ∧ ch E b = -1

private lemma weight_sep {n : ℕ} {H : Finset (Cube n)} {b : Cube n} {E : Freq n} {d : ℕ}
    (hs : Separates H b E) (hc : E.card = d) (hmin : ∀ S, Separates H b S → d ≤ S.card) :
    weight H b E = d := by
  apply le_antisymm
  · simpa only [hc] using weight_le (rep_self H b E)
  · obtain ⟨T, hr, he⟩ := weight_witness H b E
    rw [← he]
    exact hmin T ⟨fun x hx => (hr.1 x hx).trans (hs.1 x hx), hr.2.trans hs.2⟩

private lemma weight_empty {n : ℕ} (H : Finset (Cube n)) (b : Cube n) : weight H b ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using weight_le (rep_self H b ∅)

private lemma multiplier_trivial {n : ℕ} {H : Finset (Cube n)} {b : Cube n} {E S : Freq n} {d : ℕ}
    (hs : Separates H b E) (hd : weight H b E = d) (ht : ∀ x ∈ H, ch S x = 1) :
    multiplier H b E S * ch S b = d := by
  have hSx (x : Cube n) (hx : x ∈ H) : ch (S ∆ E) x = 1 := by
    rw [ch_symmDiff, ht x hx, hs.1 x hx, one_mul]
  have hcases : ch S b = 1 ∨ ch S b = -1 := by rw [ch_par]; split <;> simp
  rcases hcases with hh | hh
  · have he : Rep H b (∅ : Freq n) S :=
      ⟨fun x hx => by rw [ht x hx, ch_empty], by rw [hh, ch_empty]⟩
    have he' : Rep H b E (S ∆ E) := ⟨fun x hx => (hSx x hx).trans (hs.1 x hx).symm, by
      rw [ch_symmDiff, hh, one_mul]⟩
    rw [multiplier, ← weight_eq he, ← weight_eq he', weight_empty, hd, hh]
    norm_num
  · have he : Rep H b E S := ⟨fun x hx => (ht x hx).trans (hs.1 x hx).symm, hh.trans hs.2.symm⟩
    have he' : Rep H b (∅ : Freq n) (S ∆ E) := ⟨fun x hx => by rw [hSx x hx, ch_empty], by
      rw [ch_symmDiff, hh, hs.2, ch_empty]; norm_num⟩
    rw [multiplier, ← weight_eq he, ← weight_eq he', weight_empty, hd, hh]
    push_cast
    ring
private noncomputable def kernel {n : ℕ} (w : Freq n → ℝ) (x y : Cube n) : ℝ :=
  (∑ S, w S * (ch S x * ch S y)) / freqCard n

private lemma kernel_symm {n : ℕ} (w : Freq n → ℝ) (x y : Cube n) :
    kernel w x y = kernel w y x := by
  simp only [kernel, mul_comm (ch _ x) (ch _ y)]

private lemma kernel_rect {n : ℕ} (w : Freq n → ℝ) (A B : Finset (Cube n)) :
    (∑ x ∈ A, ∑ y ∈ B, kernel w x y) =
      (∑ S, w S * (transform A S * transform B S)) / freqCard n := by
  simp only [kernel, ← sum_div, spectrum_sum A B w]

private lemma kernel_rect_bound {n : ℕ} (w : Freq n → ℝ) (hw : ∀ S, |w S| ≤ 1)
    (A B : Finset (Cube n)) :
    |∑ x ∈ A, ∑ y ∈ B, kernel w x y| ≤ Real.sqrt ((A.card : ℝ) * B.card) := by
  rw [kernel_rect, abs_div, abs_of_pos (freqCard_pos n), div_le_iff₀ (freqCard_pos n)]
  calc
    _ ≤ ∑ S, |w S * (transform A S * transform B S)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S, |transform A S| * |transform B S| := by
      apply sum_le_sum
      intro S hS
      rw [abs_mul, abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw S) (by positivity : 0 ≤ |transform A S| * |transform B S|)
    _ ≤ Real.sqrt (∑ S, |transform A S| ^ 2) * Real.sqrt (∑ S, |transform B S| ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      simp only [sq_abs, parseval]
      rw [Real.sqrt_mul (freqCard_pos n).le, Real.sqrt_mul (freqCard_pos n).le,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ A.card)]
      have hh := Real.mul_self_sqrt (freqCard_pos n).le
      calc
        _ = (Real.sqrt (freqCard n) * Real.sqrt (freqCard n)) * (Real.sqrt A.card * Real.sqrt B.card) := by ring
        _ = _ := by rw [hh, mul_comm]

private noncomputable def advWeights {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (E : Freq n)
    (S : Freq n) : ℝ := multiplier H b E S * ch S b

private noncomputable def diffWeights {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (E : Freq n)
    (i : Fin n) (S : Freq n) : ℝ :=
  (multiplier H b E S - multiplier H b E (S ∆ {i})) / 2 * ch S b

private lemma diffWeights_bound {n : ℕ} (H : Finset (Cube n)) (b : Cube n) (E : Freq n)
    (i : Fin n) (S : Freq n) : |diffWeights H b E i S| ≤ 1 := by
  rw [diffWeights, abs_mul, ch_abs, mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
  exact multiplier_lip H b E S i

private lemma disagree_sign {n : ℕ} {c b x y : Cube n} {i : Fin n}
    (h : addv c x i ≠ addv (addv c b) y i) : ch {i} b * (ch {i} x * ch {i} y) = -1 := by
  simp only [ch_single]
  unfold addv at h
  cases hc : c i <;> cases hb : b i <;> cases hx : x i <;> cases hy : y i <;>
    simp_all [sgn] <;> norm_num

private lemma kernel_disagree {n : ℕ} (H : Finset (Cube n)) (E : Freq n)
    {c b x y : Cube n} {i : Fin n} (h : addv c x i ≠ addv (addv c b) y i) :
    kernel (advWeights H b E) x y = kernel (diffWeights H b E i) x y := by
  let f (S : Freq n) := advWeights H b E S * (ch S x * ch S y)
  have hshift := (toggle ({i} : Freq n)).sum_comp f
  change (∑ S : Freq n, f (S ∆ {i})) = ∑ S : Freq n, f S at hshift
  have hsgn := disagree_sign h
  have hf (S : Freq n) : f (S ∆ {i}) = -(multiplier H b E (S ∆ {i}) * ch S b * (ch S x * ch S y)) := by
    simp only [f, advWeights, ch_symmDiff]
    linear_combination multiplier H b E (S ∆ {i}) * ch S b * ch S x * ch S y * hsgn
  change (∑ S, f S) / freqCard n = _
  unfold kernel
  congr 1
  calc
    (∑ S, f S) = ((∑ S, f S) + ∑ S, f (S ∆ {i})) / 2 := by rw [hshift]; ring
    _ = ∑ S, diffWeights H b E i S * (ch S x * ch S y) := by
      rw [← sum_add_distrib, Finset.sum_div]
      apply sum_congr rfl
      intro S hS
      rw [hf]
      simp only [f, advWeights, diffWeights]
      ring

private lemma adv_rect_bound {n : ℕ} (H : Finset (Cube n)) (c b : Cube n) (E : Freq n)
    (i : Fin n) (A B : Finset (Cube n))
    (h : ∀ x ∈ A, ∀ y ∈ B, addv c x i ≠ addv (addv c b) y i) :
    |∑ x ∈ A, ∑ y ∈ B, kernel (advWeights H b E) x y| ≤ Real.sqrt ((A.card : ℝ) * B.card) := by
  have he : (∑ x ∈ A, ∑ y ∈ B, kernel (advWeights H b E) x y) =
      ∑ x ∈ A, ∑ y ∈ B, kernel (diffWeights H b E i) x y := by
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => kernel_disagree H E (h x hx y hy)
  rw [he]
  exact kernel_rect_bound _ (diffWeights_bound H b E i) A B

private lemma transform_trivial_or_zero {n : ℕ} (H : Finset (Cube n))
    (hc : ∀ x ∈ H, ∀ y ∈ H, addv x y ∈ H) (S : Freq n) :
    (∀ x ∈ H, ch S x = 1) ∨ transform H S = 0 := by
  classical
  by_cases h : ∀ x ∈ H, ch S x = 1
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨x, hx, hn⟩ := h
    have hneg : ch S x = -1 := by
      rw [ch_par] at hn ⊢
      split at hn <;> simp_all
    let e : Cube n ≃ Cube n := ⟨addv x, addv x, addv_cancel x, addv_cancel x⟩
    have he (y : Cube n) : y ∈ H ↔ e y ∈ H := by
      change y ∈ H ↔ addv x y ∈ H
      constructor
      · exact hc x hx y
      · intro hy
        simpa only [addv_cancel] using hc x hx (addv x y) hy
    have hshift : (∑ y ∈ H, ch S (addv x y)) = ∑ y ∈ H, ch S y := by
      exact Finset.sum_equiv e he (fun _ _ => rfl)
    simp only [ch_add, hneg, neg_one_mul, sum_neg_distrib] at hshift
    exact (by unfold transform; linarith)

private lemma adv_row {n : ℕ} {H : Finset (Cube n)} {b : Cube n} {E : Freq n} {d : ℕ}
    (hc : ∀ x ∈ H, ∀ y ∈ H, addv x y ∈ H) (hs : Separates H b E) (hd : weight H b E = d)
    {x : Cube n} (hx : x ∈ H) : (∑ y ∈ H, kernel (advWeights H b E) x y) = d := by
  classical
  have he := kernel_rect (advWeights H b E) ({x} : Finset (Cube n)) H
  simp only [sum_singleton, transform] at he
  rw [he, div_eq_iff (ne_of_gt (freqCard_pos n))]
  have hterm (S : Freq n) :
      advWeights H b E S * (ch S x * ∑ y ∈ H, ch S y) = (d : ℝ) * (ch S x * ∑ y ∈ H, ch S y) := by
    rcases transform_trivial_or_zero H hc S with ht | hz
    · rw [advWeights, multiplier_trivial hs hd ht]
    · rw [transform] at hz
      rw [hz]
      simp
  have hinner : (∑ S : Freq n, ch S x * ∑ y ∈ H, ch S y) = freqCard n := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [orthog, sum_ite_eq, ite_eq_left hx]
  rw [sum_congr rfl (fun S _ => hterm S), ← mul_sum, hinner]

private lemma adv_col {n : ℕ} {H : Finset (Cube n)} {b : Cube n} {E : Freq n} {d : ℕ}
    (hc : ∀ x ∈ H, ∀ y ∈ H, addv x y ∈ H) (hs : Separates H b E) (hd : weight H b E = d)
    {y : Cube n} (hy : y ∈ H) : (∑ x ∈ H, kernel (advWeights H b E) x y) = d := by
  simp_rw [kernel_symm (advWeights H b E) _ y]
  exact adv_row hc hs hd hy
private noncomputable def rectSum {α : Type} (K : α → α → ℝ) (A B : Finset α) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, K a b

private theorem rectSum_transpose {α : Type} (K : α → α → ℝ) (A B : Finset α) :
    rectSum (fun b a => K a b) B A = rectSum K A B := by
  unfold rectSum
  exact Finset.sum_comm

private theorem rect_sqrt_pair (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a * c) + Real.sqrt (b * d) ≤ Real.sqrt ((a + b) * (c + d)) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul (add_nonneg ha hb)]
  simpa [Fintype.univ_bool] using
    (Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Bool)
      (f := fun i => if i then a else b) (g := fun i => if i then c else d)
      (by intro i; cases i <;> simp [ha, hb])
      (by intro i; cases i <;> simp [hc, hd]))

private theorem rect_filter_row_split {α : Type} (K : α → α → ℝ) (A B : Finset α)
    (p : α → Prop) [DecidablePred p] (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h₁ : |rectSum K (A.filter p) B| ≤ Real.sqrt (l * (A.filter p).card * B.card))
    (h₂ : |rectSum K (A.filter (fun a => ¬p a)) B| ≤
      Real.sqrt (r * (A.filter (fun a => ¬p a)).card * B.card)) :
    |rectSum K A B| ≤ Real.sqrt ((l + r) * A.card * B.card) := by
  have hsum : rectSum K (A.filter p) B + rectSum K (A.filter (fun a => ¬p a)) B =
      rectSum K A B :=
    Finset.sum_filter_add_sum_filter_not A p (fun a => ∑ b ∈ B, K a b)
  have hcard : ((A.filter p).card : ℝ) + (A.filter (fun a => ¬p a)).card = A.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := A) p)
  have hcs := rect_sqrt_pair l r ((A.filter p).card * (B.card : ℝ))
    ((A.filter (fun a => ¬p a)).card * (B.card : ℝ)) hl hr (by positivity) (by positivity)
  calc
    |rectSum K A B| = |rectSum K (A.filter p) B + rectSum K (A.filter (fun a => ¬p a)) B| :=
      congrArg abs hsum.symm
    _ ≤ |rectSum K (A.filter p) B| + |rectSum K (A.filter (fun a => ¬p a)) B| := abs_add_le _ _
    _ ≤ Real.sqrt (l * (A.filter p).card * B.card) +
        Real.sqrt (r * (A.filter (fun a => ¬p a)).card * B.card) := add_le_add h₁ h₂
    _ ≤ Real.sqrt ((l + r) * A.card * B.card) := by
      simpa only [← add_mul, hcard, ← mul_assoc] using hcs

private theorem rect_filter_col_split {α : Type} (K : α → α → ℝ) (A B : Finset α)
    (p : α → Prop) [DecidablePred p] (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h₁ : |rectSum K A (B.filter p)| ≤ Real.sqrt (l * A.card * (B.filter p).card))
    (h₂ : |rectSum K A (B.filter (fun b => ¬p b))| ≤
      Real.sqrt (r * A.card * (B.filter (fun b => ¬p b)).card)) :
    |rectSum K A B| ≤ Real.sqrt ((l + r) * A.card * B.card) := by
  rw [← rectSum_transpose K A B, mul_right_comm]
  apply rect_filter_row_split (fun b a => K a b) B A p l r hl hr
  · rwa [rectSum_transpose, mul_right_comm]
  · rwa [rectSum_transpose, mul_right_comm]

private theorem rect_homogeneous {n : ℕ} {α : Type} [DecidableEq α]
    (u v : α → Fin n → Bool) (K : α → α → ℝ)
    (hK : ∀ (i : Fin n) (A B : Finset α), (∀ a ∈ A, ∀ b ∈ B, u a i ≠ v b i) →
      |∑ a ∈ A, ∑ b ∈ B, K a b| ≤ Real.sqrt ((A.card : ℝ) * B.card))
    (F : DMFormula n) (A B : Finset α)
    (hA : ∀ a ∈ A, F.eval (u a) = true) (hB : ∀ b ∈ B, F.eval (v b) = false) :
    |rectSum K A B| ≤ Real.sqrt ((F.leaves : ℝ) * A.card * B.card) := by
  induction F generalizing A B with
  | lit i sign =>
    simp only [DMFormula.leaves, Nat.cast_one, one_mul]
    apply hK i A B
    intro a ha b hb hab
    have he : (DMFormula.lit i sign).eval (u a) = (DMFormula.lit i sign).eval (v b) := by
      simp only [DMFormula.eval, hab]
    exact (by decide : true ≠ false) ((hA a ha).symm.trans (he.trans (hB b hb)))
  | and P Q ihP ihQ =>
    have ha : ∀ a ∈ A, P.eval (u a) = true ∧ Q.eval (u a) = true := by
      intro a h
      simpa only [DMFormula.eval, Bool.and_eq_true_eq_eq_true_and_eq_true] using hA a h
    have hb : ∀ b ∈ B, P.eval (v b) = false ∨ Q.eval (v b) = false := by
      intro b h
      simpa only [DMFormula.eval, Bool.and_eq_false_eq_eq_false_or_eq_false] using hB b h
    simp only [DMFormula.leaves, Nat.cast_add]
    refine rect_filter_col_split K A B (fun b => P.eval (v b) = false)
      (P.leaves : ℝ) (Q.leaves : ℝ) (by positivity) (by positivity) ?_ ?_
    · exact ihP A _ (fun a h => (ha a h).1) (fun b h => (Finset.mem_filter.mp h).2)
    · refine ihQ A _ (fun a h => (ha a h).2) ?_
      intro b h
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp h
      exact (hb b hmem).resolve_left hp
  | or P Q ihP ihQ =>
    have ha : ∀ a ∈ A, P.eval (u a) = true ∨ Q.eval (u a) = true := by
      intro a h
      simpa only [DMFormula.eval, Bool.or_eq_true_eq_eq_true_or_eq_true] using hA a h
    have hb : ∀ b ∈ B, P.eval (v b) = false ∧ Q.eval (v b) = false := by
      intro b h
      simpa only [DMFormula.eval, Bool.or_eq_false_eq_eq_false_and_eq_false] using hB b h
    simp only [DMFormula.leaves, Nat.cast_add]
    refine rect_filter_row_split K A B (fun a => P.eval (u a) = true)
      (P.leaves : ℝ) (Q.leaves : ℝ) (by positivity) (by positivity) ?_ ?_
    · exact ihP _ B (fun a h => (Finset.mem_filter.mp h).2) (fun b h => (hb b h).1)
    · refine ihQ _ B ?_ (fun b h => (hb b h).2)
      intro a h
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp h
      exact (ha a hmem).resolve_left hp

private theorem rect_card_partition {α : Type} (f : α → Bool) (A : Finset α) :
    ((A.filter (fun a => f a = true)).card : ℝ) + (A.filter (fun a => f a = false)).card =
      A.card := by
  have hfilter : A.filter (fun a => ¬f a = true) = A.filter (fun a => f a = false) := by
    apply Finset.filter_congr
    intro a _
    rw [Bool.eq_false_eq_not_eq_true]
  rw [← hfilter]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (s := A) (fun a => f a = true))

theorem formula_matrix_bound {n : ℕ} {α : Type} [DecidableEq α]
    (u v : α → Fin n → Bool) (K : α → α → ℝ)
    (hK : ∀ (i : Fin n) (A B : Finset α), (∀ a ∈ A, ∀ b ∈ B, u a i ≠ v b i) →
      |∑ a ∈ A, ∑ b ∈ B, K a b| ≤ Real.sqrt ((A.card : ℝ) * B.card))
    (F : DMFormula n) (A B : Finset α) :
    ((∑ a ∈ A.filter (fun a => F.eval (u a) = true),
        ∑ b ∈ B.filter (fun b => F.eval (v b) = false), K a b) -
      (∑ a ∈ A.filter (fun a => F.eval (u a) = false),
        ∑ b ∈ B.filter (fun b => F.eval (v b) = true), K a b)) ^ 2 ≤
      (F.leaves : ℝ) * A.card * B.card := by
  let A₁ := A.filter (fun a => F.eval (u a) = true)
  let A₀ := A.filter (fun a => F.eval (u a) = false)
  let B₁ := B.filter (fun b => F.eval (v b) = true)
  let B₀ := B.filter (fun b => F.eval (v b) = false)
  change (rectSum K A₁ B₀ - rectSum K A₀ B₁) ^ 2 ≤ _
  have hKt (i : Fin n) (C D : Finset α) (h : ∀ b ∈ C, ∀ a ∈ D, v b i ≠ u a i) :
      |rectSum (fun b a => K a b) C D| ≤ Real.sqrt ((C.card : ℝ) * D.card) := by
    rw [rectSum_transpose, mul_comm (C.card : ℝ) (D.card : ℝ)]
    exact hK i D C (fun a ha b hb => Ne.symm (h b hb a ha))
  have h₁ := rect_homogeneous u v K hK F A₁ B₀
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  have h₀ := rect_homogeneous v u (fun b a => K a b) hKt F B₁ A₀
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
  rw [rectSum_transpose, mul_right_comm] at h₀
  have ha : (A₁.card : ℝ) + A₀.card = A.card := rect_card_partition (fun a => F.eval (u a)) A
  have hb : (B₀.card : ℝ) + B₁.card = B.card := by
    rw [add_comm]
    exact rect_card_partition (fun b => F.eval (v b)) B
  have hcs := rect_sqrt_pair (A₁.card : ℝ) (A₀.card : ℝ) (B₀.card : ℝ) (B₁.card : ℝ)
    (by positivity) (by positivity) (by positivity) (by positivity)
  rw [ha, hb] at hcs
  have hL : 0 ≤ (F.leaves : ℝ) := by positivity
  have hbound : |rectSum K A₁ B₀ - rectSum K A₀ B₁| ≤
      Real.sqrt ((F.leaves : ℝ) * A.card * B.card) := calc
    _ ≤ |rectSum K A₁ B₀| + |rectSum K A₀ B₁| := by
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (rectSum K A₁ B₀) (-rectSum K A₀ B₁)
    _ ≤ Real.sqrt ((F.leaves : ℝ) * A₁.card * B₀.card) +
        Real.sqrt ((F.leaves : ℝ) * A₀.card * B₁.card) := add_le_add h₁ h₀
    _ = Real.sqrt F.leaves * (Real.sqrt ((A₁.card : ℝ) * B₀.card) +
        Real.sqrt ((A₀.card : ℝ) * B₁.card)) := by
      simp only [mul_assoc (F.leaves : ℝ), Real.sqrt_mul hL, mul_add]
    _ ≤ Real.sqrt F.leaves * Real.sqrt ((A.card : ℝ) * B.card) :=
      mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((F.leaves : ℝ) * A.card * B.card) := by
      rw [mul_assoc, Real.sqrt_mul hL]
  have hs := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hbound
  rwa [sq_abs, Real.sq_sqrt (by positivity)] at hs

private theorem parityFrag_decide_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) =
      Bool.xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rw [Nat.add_mod a b 2]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide

private theorem parityFrag_xor_gate (z a b : Bool) :
    ((Bool.xor true a && Bool.xor z b) || (a && Bool.xor (!z) b)) =
      Bool.xor z (Bool.xor a b) := by
  cases z <;> cases a <;> cases b <;> rfl

-- A capacity of `2^k` allows at most `k` binary parity combinations per path.
private theorem parityFrag_le_pow {n : ℕ} (k : ℕ) :
    ∀ (S : Finset (Fin n)), S.Nonempty → S.card ≤ 2 ^ k → ∀ z : Bool,
      ∃ F : DMFormula n, F.leaves ≤ (2 ^ k) ^ 2 ∧
        ∀ x, F.eval x = Bool.xor z (decide ((S.filter (fun i => x i = true)).card % 2 = 1)) := by
  induction k with
  | zero =>
      intro S hne hBound z
      have hcard : S.card = 1 := by
        have hp := hne.card_pos
        simp only [pow_zero] at hBound
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨.lit i (!z), by simp [DMFormula.leaves], ?_⟩
      intro x
      cases z <;> cases hx : x i <;>
        simp [DMFormula.eval, Finset.filter_singleton, hx, Bool.false_xor, Bool.true_xor]
  | succ k ih =>
      intro S hne hBound z
      have hFour : ((2 : ℕ) ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by
        rw [pow_succ 2 k]
        ring
      by_cases hsmall : S.card ≤ 2 ^ k
      · obtain ⟨F, hF, hEval⟩ := ih S hne hsmall z
        exact ⟨F, by rw [hFour]; omega, hEval⟩
      · have hk : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
        rw [pow_succ] at hBound
        obtain ⟨A, hAS, hAcard⟩ :=
          Finset.exists_subset_card_eq (show 2 ^ k ≤ S.card by omega)
        let B := S \ A
        have hBcard : B.card = S.card - 2 ^ k := by
          change (S \ A).card = _
          rw [Finset.card_sdiff_of_subset hAS, hAcard]
        have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
        have hBn : B.Nonempty := Finset.card_pos.mp (by omega)
        have hBcap : B.card ≤ 2 ^ k := by omega
        obtain ⟨A0, hA0, eA0⟩ := ih A hAn hAcard.le false
        obtain ⟨A1, hA1, eA1⟩ := ih A hAn hAcard.le true
        obtain ⟨Bz, hBz, eBz⟩ := ih B hBn hBcap z
        obtain ⟨Bnz, hBnz, eBnz⟩ := ih B hBn hBcap (!z)
        refine ⟨.or (.and A1 Bz) (.and A0 Bnz), ?_, ?_⟩
        · simp only [DMFormula.leaves]
          rw [hFour]
          omega
        · intro x
          have hUnion : A ∪ B = S := Finset.union_sdiff_of_subset hAS
          have hDisj : Disjoint (A.filter (fun i => x i = true))
              (B.filter (fun i => x i = true)) :=
            Finset.disjoint_filter_filter (show Disjoint A B from Finset.disjoint_sdiff)
          have hSplit : (S.filter (fun i => x i = true)).card =
              (A.filter (fun i => x i = true)).card + (B.filter (fun i => x i = true)).card := by
            rw [← hUnion, Finset.filter_union, Finset.card_union_of_disjoint hDisj]
          simp only [DMFormula.eval, eA0 x, eA1 x, eBz x, eBnz x, Bool.false_xor]
          rw [hSplit, parityFrag_decide_add]
          exact parityFrag_xor_gate z _ _

theorem parity_formula {n : ℕ} (S : Finset (Fin n)) (hne : S.Nonempty) (z : Bool) :
    ∃ F : DMFormula n, F.leaves < 4 * S.card ^ 2 ∧
      ∀ x, F.eval x = Bool.xor z (decide ((S.filter (fun i => x i = true)).card % 2 = 1)) := by
  have hcap : (2 : ℕ) ^ Nat.clog 2 S.card < 2 * S.card := by
    by_cases hone : S.card = 1
    · norm_num [hone]
    · have hgt : 1 < S.card := by
        have hp := hne.card_pos
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.clog_pos (by decide : 1 < (2 : ℕ)) hgt))
      have hprev := Nat.pow_pred_clog_lt_self 2 hgt
      rw [hj, Nat.pred_succ] at hprev
      rw [hj, pow_succ]
      omega
  obtain ⟨F, hF, hEval⟩ := parityFrag_le_pow (Nat.clog 2 S.card) S hne
    (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) S.card) z
  refine ⟨F, hF.trans_lt ?_, hEval⟩
  calc
    ((2 : ℕ) ^ Nat.clog 2 S.card) ^ 2 < (2 * S.card) ^ 2 :=
      Nat.pow_lt_pow_left hcap (by decide)
    _ = 4 * S.card ^ 2 := by ring

private lemma signed_counts {α : Type} [DecidableEq α] (K : α → α → ℝ) (H : Finset α)
    (d : ℝ) (U V : α → Bool) (hr : ∀ x ∈ H, (∑ y ∈ H, K x y) = d)
    (hc : ∀ y ∈ H, (∑ x ∈ H, K x y) = d) :
    rectSum K (H.filter (fun a => U a = true)) (H.filter (fun b => V b = false)) -
      rectSum K (H.filter (fun a => U a = false)) (H.filter (fun b => V b = true)) =
        d * (((H.filter (fun a => U a = true)).card : ℝ) - (H.filter (fun b => V b = true)).card) := by
  let A₁ := H.filter (fun a => U a = true)
  let A₀ := H.filter (fun a => U a = false)
  let B₁ := H.filter (fun b => V b = true)
  let B₀ := H.filter (fun b => V b = false)
  change rectSum K A₁ B₀ - rectSum K A₀ B₁ = d * ((A₁.card : ℝ) - B₁.card)
  have hsplit (W : α → α → ℝ) (D : Finset α) (p : α → Bool) :
      rectSum W D (H.filter (fun b => p b = false)) + rectSum W D (H.filter (fun b => p b = true)) =
        rectSum W D H := by
    have hf : H.filter (fun b => p b = false) = H.filter (fun b => ¬p b = true) := by
      apply filter_congr
      intro b _
      cases p b <;> simp
    rw [hf, add_comm]
    unfold rectSum
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_filter_add_sum_filter_not H (fun b => p b = true) (W x)
  have hval (W : α → α → ℝ) (D : Finset α) (hD : D ⊆ H)
      (hW : ∀ x ∈ H, (∑ y ∈ H, W x y) = d) : rectSum W D H = d * D.card := by
    unfold rectSum
    rw [sum_congr rfl (fun x hx => hW x (hD hx))]
    simp [mul_comm]
  have h₁ : rectSum K A₁ B₀ + rectSum K A₁ B₁ = d * A₁.card :=
    (hsplit K A₁ V).trans (hval K A₁ (filter_subset _ _) hr)
  have h₂ := (hsplit (fun y x => K x y) B₁ U).trans
    (hval (fun y x => K x y) B₁ (filter_subset _ _) hc)
  change rectSum (fun y x => K x y) B₁ A₀ + rectSum (fun y x => K x y) B₁ A₁ = d * B₁.card at h₂
  rw [rectSum_transpose K A₀ B₁, rectSum_transpose K A₁ B₁] at h₂
  linear_combination h₁ - h₂

private def hits {n : ℕ} (H : Finset (Cube n)) (F : DMFormula n) (v : Cube n) : ℕ :=
  (H.filter (fun x => F.eval (addv v x) = true)).card

private lemma lower {n : ℕ} (H : Finset (Cube n)) (c b : Cube n) (E : Freq n) (d : ℕ)
    (hc : ∀ x ∈ H, ∀ y ∈ H, addv x y ∈ H) (hs : Separates H b E) (hd : weight H b E = d)
    (F : DMFormula n) : (d * Nat.dist (hits H F c) (hits H F (addv c b)))^2 ≤ F.leaves * H.card^2 := by
  classical
  let K := kernel (advWeights H b E)
  have hb := formula_matrix_bound (addv c) (addv (addv c b)) K (adv_rect_bound H c b E) F H H
  have he := signed_counts K H d (F.eval ∘ addv c) (F.eval ∘ addv (addv c b))
    (fun _ => adv_row hc hs hd) (fun _ => adv_col hc hs hd)
  simp only [Function.comp_apply] at he
  change (rectSum K (H.filter (fun a => F.eval (addv c a) = true))
      (H.filter (fun b' => F.eval (addv (addv c b) b') = false)) -
    rectSum K (H.filter (fun a => F.eval (addv c a) = false))
      (H.filter (fun b' => F.eval (addv (addv c b) b') = true)))^2 ≤ _ at hb
  rw [he] at hb
  change ((d : ℝ) * ((hits H F c : ℝ) - hits H F (addv c b)))^2 ≤ _ at hb
  generalize hits H F c = p, hits H F (addv c b) = q at hb ⊢
  have heq : ((d : ℝ) * ((p : ℝ) - q))^2 = ((d * Nat.dist p q : ℕ) : ℝ)^2 := by
    rcases le_total p q with hp | hq
    · rw [Nat.dist_eq_sub_of_le hp, Nat.cast_mul, Nat.cast_sub hp]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hq, Nat.cast_mul, Nat.cast_sub hq]
  rw [heq, mul_assoc, ← pow_two] at hb
  exact_mod_cast hb

private lemma upper {n : ℕ} (H : Finset (Cube n)) (c b : Cube n) (E : Freq n) (d : ℕ)
    (hs : Separates H b E) (hd : E.card = d) :
    ∃ F : DMFormula n, F.leaves < 4*d^2 ∧ hits H F c = H.card ∧ hits H F (addv c b) = 0 := by
  have hE : E.Nonempty := by
    by_contra he
    have he' := not_nonempty_iff_eq_empty.mp he
    have hx := hs.2
    rw [he', ch_empty] at hx
    norm_num at hx
  obtain ⟨F, hF, hEval⟩ := parity_formula E hE (!decide (par E c = 1))
  have evalF (x : Cube n) : F.eval x = Bool.xor (!decide (par E c = 1)) (decide (par E x = 1)) :=
    hEval x
  have chA (x : Cube n) (hx : x ∈ H) : ch E (addv c x) = ch E c := by
    rw [ch_add, hs.1 x hx, mul_one]
  have chB (x : Cube n) (hx : x ∈ H) : ch E (addv (addv c b) x) = -ch E c := by
    rw [ch_add, ch_add, hs.1 x hx, hs.2, mul_one, mul_neg_one]
  have hA (x : Cube n) (hx : x ∈ H) : F.eval (addv c x) = true := by
    have hp : par E (addv c x) = 1 ↔ par E c = 1 := by
      rw [← ch_neg_one, ← ch_neg_one, chA x hx]
    rw [evalF]
    by_cases hc : par E c = 1
    · simp [hc, hp.mpr hc]
    · have h' : ¬par E (addv c x) = 1 := fun hh => hc (hp.mp hh)
      simp [hc, h']
  have hB (x : Cube n) (hx : x ∈ H) : F.eval (addv (addv c b) x) = false := by
    rw [evalF]
    by_cases hpc : par E c = 1
    · have he : ch E (addv (addv c b) x) = 1 := by
        rw [chB x hx, ch_par, ite_eq_left hpc]
        norm_num
      have hpar := (ch_one E _).mp he
      have hnot : par E (addv (addv c b) x) ≠ 1 := by omega
      simp [hpc, hnot]
    · have he : ch E (addv (addv c b) x) = -1 := by
        rw [chB x hx, ch_par, ite_eq_right hpc]
      simp [hpc, (ch_neg_one E _).mp he]
  have hA' : H.filter (fun x => F.eval (addv c x) = true) = H := filter_eq_self.mpr hA
  have hB' : H.filter (fun x => F.eval (addv (addv c b) x) = true) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx
    rw [hB x hx]
    decide
  exact ⟨F, hd ▸ hF, by simp [hits, hA'], by simp [hits, hB']⟩

private lemma solve (n : ℕ) (H : Finset (Cube n)) (c b : Cube n) (d : ℕ)
    (hc : ∀ x ∈ H, ∀ y ∈ H, addv x y ∈ H)
    (hex : ∃ S, ((∀ x ∈ H, par S x = 0) ∧ par S b = 1) ∧ S.card = d)
    (hm : ∀ S, ((∀ x ∈ H, par S x = 0) ∧ par S b = 1) → d ≤ S.card) :
    (∀ F : DMFormula n, (d * Nat.dist (hits H F c) (hits H F (addv c b)))^2 ≤ F.leaves * H.card^2) ∧
    ∃ F : DMFormula n, F.leaves < 4*d^2 ∧ hits H F c = H.card ∧ hits H F (addv c b) = 0 := by
  obtain ⟨E, hE, hd⟩ := hex
  have hs : Separates H b E := ⟨fun x hx => (ch_one E x).mpr (hE.1 x hx), (ch_neg_one E b).mpr hE.2⟩
  have hW : weight H b E = d := weight_sep hs hd (fun S hS =>
    hm S ⟨fun x hx => (ch_one S x).mp (hS.1 x hx), (ch_neg_one S b).mp hS.2⟩)
  exact ⟨lower H c b E d hc hs hW, upper H c b E d hs hd⟩

end PEqualNP.Outside.L_lib_1891

open PEqualNP.Outside.L_lib_1891

theorem PEqualNP.Outside.L_lib_1891 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ n : Nat,
      let V := Fin n → Bool
      let add := fun (x y : V) (i : Fin n) => Bool.xor (x i) (y i)
      let parity := fun (S : Finset (Fin n)) (x : V) => (S.filter (fun i => x i = true)).card % 2
      ∀ (H : Finset V) (c b : V) (d : Nat), (fun _ => false) ∈ H →
        (∀ x ∈ H, ∀ y ∈ H, add x y ∈ H) →
        let sep := fun S => (∀ x ∈ H, parity S x = 0) ∧ parity S b = 1
        (∃ S, sep S ∧ S.card = d) → (∀ S, sep S → d ≤ S.card) →
        let count := fun (F : PEqualNP.MetaComplexity.DMFormula n) (v : V) =>
          (H.filter (fun x => F.eval (add v x) = true)).card
        (∀ F : PEqualNP.MetaComplexity.DMFormula n,
          (d * Nat.dist (count F c) (count F (add c b)))^2 ≤ F.leaves * H.card^2) ∧
        ∃ F : PEqualNP.MetaComplexity.DMFormula n, F.leaves < 4*d^2 ∧
          count F c = H.card ∧ count F (add c b) = 0 := by
  dsimp only
  intro n H c b d _ hc hex hm
  have hp (S : Finset (Fin n)) (x : Cube n) :
      (@Finset.filter _ (fun i => x i = true) (fun i => Classical.propDecidable (x i = true)) S).card % 2 =
        par S x := by
    unfold par
    exact congrArg (fun T : Finset (Fin n) => T.card % 2) (Finset.filter_congr_decidable S _ _)
  simp_rw [hp] at hex hm
  have hcount (F : PEqualNP.MetaComplexity.DMFormula n) (v : Cube n) :
      (@Finset.filter _ (fun x => F.eval (fun i => Bool.xor (v i) (x i)) = true)
        (fun x => Classical.propDecidable (F.eval (fun i => Bool.xor (v i) (x i)) = true)) H).card =
        hits H F v := by
    unfold hits addv
    exact congrArg Finset.card (Finset.filter_congr_decidable H _ _)
  simp_rw [hcount]
  exact solve n H c b d hc hex hm
