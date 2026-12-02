import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7384

open Finset

noncomputable def om : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

lemma s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma om_sq : om ^ 2 = ⟨-1/2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext <;> simp [om, pow_two] <;> nlinarith [s3]

lemma om_cube : om ^ 3 = 1 := by
  rw [pow_succ, om_sq]
  apply Complex.ext <;> simp [om] <;> nlinarith [s3]

lemma om_sum : 1 + om + om ^ 2 = 0 := by
  rw [om_sq]; apply Complex.ext <;> simp [om] <;> ring

lemma om_pow_mod (m : ℕ) : om ^ m = om ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, om_cube, one_pow, one_mul]

lemma filt (m : ℕ) : ((∑ r ∈ range 3, (om ^ r) ^ m) : ℂ) = if 3 ∣ m then 3 else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, one_pow, pow_one,
    zero_add]
  rw [← pow_mul, om_pow_mod (2 * m), om_pow_mod m]
  have h := Nat.mod_lt m (by norm_num : 3 > 0)
  have h2 : 2 * m % 3 = (2 * (m % 3)) % 3 := by omega
  rw [h2]
  interval_cases hm : m % 3
  · simp [Nat.dvd_iff_mod_eq_zero, hm]; norm_num
  · have : ¬ 3 ∣ m := by omega
    simp [this]
    have := om_sum; linear_combination this
  · have : ¬ 3 ∣ m := by omega
    simp [this]
    have := om_sum
    have h4 : om ^ 4 = om := by rw [show 4 = 3 + 1 by rfl, pow_add, om_cube]; simp
    norm_num [h4]; linear_combination this

def sg (b : Bool) : ℤ := if b then 1 else -1
def ex (b : Bool) : ℕ := if b then 1 else 2

variable {n : ℕ} [NeZero n]

def tot (d : ZMod n → Bool) : ℕ := ∑ j, ex (d j)

def Dset (n : ℕ) [NeZero n] : Finset (ZMod n → Bool) := univ.filter (fun d => 3 ∣ tot d)

lemma fourier (h : ZMod n → Bool → ℂ) :
    3 * ∑ d ∈ Dset n, ∏ j, h j (d j) =
      ∑ r ∈ range 3, ∏ j, ∑ b, (om ^ r) ^ ex b * h j b := by
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  rw [Dset, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
  rw [show (∑ i, ex (d i)) = tot d from rfl, filt]
  split_ifs <;> simp

lemma card_D : (3 * (Dset n).card : ℤ) = 2 ^ n + 2 * (-1) ^ n := by
  have h := fourier (n := n) (fun _ _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fintype.sum_bool, ex] at h
  simp only [if_true, Bool.false_eq_true, if_false, pow_zero, one_pow, pow_one,
    Finset.prod_const, Finset.card_univ, ZMod.card, zero_add] at h
  have e1 : om + om ^ 2 = -1 := by linear_combination om_sum
  have e2 : (om ^ 2) + (om ^ 2) ^ 2 = -1 := by
    have h4 : om ^ 4 = om := by rw [show 4 = 3 + 1 by rfl, pow_add, om_cube]; simp
    rw [← pow_mul]; norm_num [h4]; linear_combination om_sum
  rw [e1, e2] at h
  have : ((3 * (Dset n).card : ℤ) : ℂ) = ((2 ^ n + 2 * (-1) ^ n : ℤ) : ℂ) := by
    push_cast; rw [h]; norm_num; ring
  exact_mod_cast this


lemma om_diff : om - om ^ 2 = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  rw [om_sq]; apply Complex.ext <;> simp [om]

lemma om4 : om ^ 4 = om := by rw [show 4 = 3 + 1 by rfl, pow_add, om_cube]; simp

lemma fac_norm (r : ℕ) (hr : r = 1 ∨ r = 2) (e : ℕ) :
    ‖∑ b : Bool, (om ^ r) ^ ex b * ((sg b : ℂ)) ^ e‖ = if e % 2 = 1 then Real.sqrt 3 else 1 := by
  simp only [Fintype.sum_bool, ex, sg, if_true, Bool.false_eq_true, if_false, pow_one]
  push_cast
  have hs : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  rcases Nat.even_or_odd e with he | he
  · have : e % 2 ≠ 1 := by rcases he with ⟨m, rfl⟩; omega
    rw [if_neg this, he.neg_one_pow]
    rcases hr with rfl | rfl
    · simp; rw [show om + om ^ 2 = -1 by linear_combination om_sum]; simp
    · simp; rw [← pow_mul]; norm_num [om4]
      rw [show om ^ 2 + om = -1 by linear_combination om_sum]; simp
  · have : e % 2 = 1 := Nat.odd_iff.mp he
    rw [if_pos this, he.neg_one_pow]
    rcases hr with rfl | rfl
    · simp; rw [← sub_eq_add_neg, om_diff]; simp [abs_of_nonneg hs]
    · simp; rw [← pow_mul]; norm_num [om4]
      rw [← sub_eq_add_neg, show om ^ 2 - om = -(om - om ^ 2) by ring, norm_neg, om_diff]
      simp [abs_of_nonneg hs]

lemma fac0 (e : ℕ) (he : e % 2 = 1) :
    ∑ b : Bool, (om ^ 0) ^ ex b * ((sg b : ℂ)) ^ e = 0 := by
  simp only [Fintype.sum_bool, ex, sg, if_true, Bool.false_eq_true, if_false, pow_zero, one_pow,
    one_mul]
  push_cast
  rw [(Nat.odd_iff.mpr he).neg_one_pow]; simp

lemma bound_e (e : ZMod n → ℕ) (ht : (univ.filter (fun j => e j % 2 = 1)).Nonempty) :
    3 * |((∑ d ∈ Dset n, ∏ j, sg (d j) ^ e j : ℤ) : ℝ)| ≤
      2 * Real.sqrt 3 ^ (univ.filter (fun j => e j % 2 = 1)).card := by
  have hF := fourier (n := n) (fun j b => ((sg b : ℂ)) ^ e j)
  have key : ‖((3 * ∑ d ∈ Dset n, ∏ j, sg (d j) ^ e j : ℤ) : ℂ)‖ ≤
      2 * Real.sqrt 3 ^ (univ.filter (fun j => e j % 2 = 1)).card := by
    push_cast; rw [hF]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    obtain ⟨j0, hj0⟩ := ht
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) (fac0 _ (Finset.mem_filter.mp hj0).2), zero_add]
    have hp : ∀ r, (r = 1 ∨ r = 2) → ‖∏ j, ∑ b : Bool, (om ^ r) ^ ex b * ((sg b : ℂ)) ^ e j‖
        = Real.sqrt 3 ^ (univ.filter (fun j => e j % 2 = 1)).card := by
      intro r hr
      rw [norm_prod]; simp_rw [fac_norm r hr]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    calc _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [hp 1 (Or.inl rfl), hp 2 (Or.inr rfl)]; ring
  have : ‖((3 * ∑ d ∈ Dset n, ∏ j, sg (d j) ^ e j : ℤ) : ℂ)‖ =
      3 * |((∑ d ∈ Dset n, ∏ j, sg (d j) ^ e j : ℤ) : ℝ)| := by
    rw [Complex.norm_intCast]; push_cast; rw [abs_mul]; norm_num
  linarith
def chi (S : Finset (ZMod n)) (d : ZMod n → Bool) : ℤ := ∏ i ∈ S, -(sg (d (i - 1)) * sg (d i))

def eS (S : Finset (ZMod n)) (j : ZMod n) : ℕ :=
  (if j ∈ S then 1 else 0) + (if j + 1 ∈ S then 1 else 0)

lemma prod_mem_pow (S : Finset (ZMod n)) (f : ZMod n → ℤ) :
    ∏ j, f j ^ (if j ∈ S then 1 else 0) = ∏ j ∈ S, f j := by
  simp only [pow_ite, pow_one, pow_zero]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma chi_eq (S : Finset (ZMod n)) (d : ZMod n → Bool) :
    chi S d = (-1) ^ S.card * ∏ j, sg (d j) ^ eS S j := by
  unfold chi eS
  simp_rw [pow_add, Finset.prod_mul_distrib]
  rw [prod_mem_pow]
  have h1 : ∏ j, sg (d j) ^ (if j + 1 ∈ S then 1 else 0) = ∏ i ∈ S, sg (d (i - 1)) := by
    rw [← prod_mem_pow S (fun i => sg (d (i - 1)))]
    exact Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun j => by by_cases h : j + 1 ∈ S <;> simp [h])
  rw [h1]
  have : ∀ i ∈ S, -(sg (d (i - 1)) * sg (d i)) = (-1) * (sg (d (i - 1)) * sg (d i)) := by
    intro i _; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const]
  ring

lemma chi_mul (S T : Finset (ZMod n)) (d : ZMod n → Bool) :
    chi S d * chi T d = (-1) ^ (S.card + T.card) * ∏ j, sg (d j) ^ (eS S j + eS T j) := by
  rw [chi_eq, chi_eq]; simp_rw [pow_add, Finset.prod_mul_distrib]; ring

lemma chi_sq (S : Finset (ZMod n)) (d : ZMod n → Bool) : chi S d * chi S d = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro i _
  cases d (i - 1) <;> cases d i <;> simp [sg]

lemma odd_sub (S T : Finset (ZMod n)) :
    univ.filter (fun j => (eS S j + eS T j) % 2 = 1) ⊆
      ((S ∪ T) ∪ (S.image (fun i => i - 1) ∪ T.image (fun i => i - 1))) := by
  intro j hj
  have hj' : (eS S j + eS T j) % 2 = 1 := (Finset.mem_filter.mp hj).2
  simp only [Finset.mem_union, Finset.mem_image]
  by_cases a : j ∈ S
  · exact Or.inl (Or.inl a)
  by_cases b : j ∈ T
  · exact Or.inl (Or.inr b)
  by_cases c : j + 1 ∈ S
  · exact Or.inr (Or.inl ⟨j + 1, c, by ring⟩)
  by_cases e : j + 1 ∈ T
  · exact Or.inr (Or.inr ⟨j + 1, e, by ring⟩)
  simp [eS, a, b, c, e] at hj'

lemma odd_card (S T : Finset (ZMod n)) :
    (univ.filter (fun j => (eS S j + eS T j) % 2 = 1)).card ≤ 2 * (S.card + T.card) := by
  refine (Finset.card_le_card (odd_sub S T)).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le S T
  have := Finset.card_union_le (S.image (fun i => i - 1)) (T.image (fun i => i - 1))
  have := Finset.card_image_le (s := S) (f := fun i => i - 1)
  have := Finset.card_image_le (s := T) (f := fun i => i - 1)
  omega

lemma closed_univ (V : Finset (ZMod n)) (hV : V.Nonempty) (h : ∀ j, j ∈ V → j + 1 ∈ V) :
    V = univ := by
  obtain ⟨x0, hx0⟩ := hV
  have hm : ∀ m : ℕ, x0 + (m : ZMod n) ∈ V := by
    intro m; induction m with
    | zero => simpa using hx0
    | succ m ih => have := h _ ih; rwa [Nat.cast_succ, ← add_assoc]
  apply Finset.eq_univ_of_forall; intro y
  have := hm (y - x0).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

lemma odd_nonempty (S T : Finset (ZMod n)) (hST : S ≠ T) (hc : S.card + T.card < n) :
    (univ.filter (fun j => (eS S j + eS T j) % 2 = 1)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
  have hcl : ∀ j, j ∈ symmDiff S T → j + 1 ∈ symmDiff S T := by
    intro j hj
    have := hne (Finset.mem_univ j)
    simp only [eS] at this
    rw [Finset.mem_symmDiff] at hj ⊢
    by_cases a : j ∈ S <;> by_cases b : j ∈ T <;> by_cases c : j + 1 ∈ S <;>
      by_cases e : j + 1 ∈ T <;> simp_all
  have hu := closed_univ _ (Finset.symmDiff_nonempty.mpr hST) hcl
  have h1 : (symmDiff S T).card ≤ S.card + T.card :=
    (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)
  rw [hu, Finset.card_univ, ZMod.card] at h1
  omega

lemma gram_bound (S T : Finset (ZMod n)) (hST : S ≠ T) (hc : S.card + T.card < n) :
    3 * |∑ d ∈ Dset n, chi S d * chi T d| ≤ 2 * 3 ^ (S.card + T.card) := by
  have hb := bound_e (n := n) (fun j => eS S j + eS T j) (odd_nonempty S T hST hc)
  have hs1 : (1:ℝ) ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpow : Real.sqrt 3 ^ (univ.filter (fun j => (eS S j + eS T j) % 2 = 1)).card ≤
      (3:ℝ) ^ (S.card + T.card) := by
    calc _ ≤ Real.sqrt 3 ^ (2 * (S.card + T.card)) := pow_le_pow_right₀ hs1 (odd_card S T)
      _ = _ := by rw [pow_mul, show Real.sqrt 3 ^ 2 = 3 by rw [pow_two, s3]]
  simp_rw [chi_mul]
  rw [← Finset.mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have : ((3 * |∑ d ∈ Dset n, ∏ j, sg (d j) ^ (eS S j + eS T j)| : ℤ) : ℝ) ≤
      ((2 * 3 ^ (S.card + T.card) : ℤ) : ℝ) := by
    push_cast at hb ⊢; linarith
  exact_mod_cast this


lemma chi_empty (d : ZMod n → Bool) : chi (∅ : Finset (ZMod n)) d = 1 := by simp [chi]

def Idx (n k : ℕ) [NeZero n] := {S : Finset (ZMod n) // S.Nonempty ∧ S.card ≤ k}

instance (k : ℕ) : Fintype (Idx n k) := by unfold Idx; infer_instance
instance (k : ℕ) : DecidableEq (Idx n k) := by unfold Idx; infer_instance

lemma l1_bound {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I I ℤ) (Z K : ℤ) (p : I → ℤ)
    (hdiag : ∀ i, G i i = Z) (hoff : ∀ i j, i ≠ j → 3 * |G i j| ≤ 2 * p i * p j)
    (hp0 : ∀ i, 0 ≤ p i) (hpK : ∀ i, p i ≤ K) (x : I → ℤ) :
    3 * Z * ∑ i, |x i| ≤ 3 * ∑ i, |(G.mulVec x) i| + 2 * K * (∑ i, p i) * ∑ i, |x i| := by
  have hrow : ∀ i, 3 * Z * |x i| ≤ 3 * |(G.mulVec x) i| + ∑ j, 2 * p i * p j * |x j| := by
    intro i
    have hsplit : (G.mulVec x) i = Z * x i + ∑ j ∈ univ.erase i, G i j * x j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
    have h1 : 3 * |∑ j ∈ univ.erase i, G i j * x j| ≤ ∑ j, 2 * p i * p j * |x j| := by
      calc 3 * |∑ j ∈ univ.erase i, G i j * x j| ≤ ∑ j ∈ univ.erase i, 3 * |G i j * x j| := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (by norm_num)
        _ ≤ ∑ j ∈ univ.erase i, 2 * p i * p j * |x j| := by
            apply Finset.sum_le_sum; intro j hj
            rw [abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hoff i j (Finset.ne_of_mem_erase hj).symm)
              (abs_nonneg _)
        _ ≤ ∑ j, 2 * p i * p j * |x j| := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            intro j _ _; have := hp0 i; have := hp0 j; positivity
    have h2 : |Z * x i| ≤ |(G.mulVec x) i| + |∑ j ∈ univ.erase i, G i j * x j| := by
      rw [show Z * x i = (G.mulVec x) i - ∑ j ∈ univ.erase i, G i j * x j by rw [hsplit]; ring]
      exact abs_sub _ _
    have hZ : 3 * Z * |x i| = 3 * |Z * x i| ∨ Z < 0 := by
      rcases le_or_gt 0 Z with h | h
      · left; rw [abs_mul, abs_of_nonneg h]; ring
      · right; exact h
    rcases hZ with hZ | hZ
    · rw [hZ]; linarith
    · have : 3 * Z * |x i| ≤ 0 := by
        have := abs_nonneg (x i); nlinarith
      have : 0 ≤ ∑ j, 2 * p i * p j * |x j| := by
        apply Finset.sum_nonneg; intro j _; have := hp0 i; have := hp0 j; positivity
      have := abs_nonneg ((G.mulVec x) i)
      linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ univ) => hrow i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hdouble : ∑ i, ∑ j, 2 * p i * p j * |x j| = 2 * (∑ i, p i) * ∑ j, p j * |x j| := by
    calc _ = ∑ i, (2 * p i) * ∑ j, p j * |x j| := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hPK : ∑ j, p j * |x j| ≤ K * ∑ j, |x j| := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_right (hpK j) (abs_nonneg _)
  have hP0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp0 i)
  rw [hdouble] at hsum
  nlinarith

lemma solve {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I I ℤ) (Z K P : ℤ) (p : I → ℤ)
    (b : I → ℤ)
    (hdiag : ∀ i, G i i = Z) (hoff : ∀ i j, i ≠ j → 3 * |G i j| ≤ 2 * p i * p j)
    (hp0 : ∀ i, 0 ≤ p i) (hpK : ∀ i, p i ≤ K) (hP : ∑ i, p i = P) (hPpos : 0 < P)
    (hb : ∀ i, 3 * |b i| ≤ 2 * p i) (hZ : 2 * (1 + K) * P ≤ 3 * Z) :
    ∃ (D : ℤ) (A : I → ℤ), D ≠ 0 ∧ G.mulVec A = D • (-b) ∧ ∑ i, |A i| ≤ |D| := by
  have hl1 := l1_bound G Z K p hdiag hoff hp0 hpK
  rw [hP] at hl1
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := G)).mpr h0
    have := hl1 v
    rw [hv] at this
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, zero_add] at this
    have hs0 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hs : ∑ i, |v i| = 0 := by nlinarith
    apply hv0; funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).mp hs i
      (Finset.mem_univ i)
    simpa using this
  refine ⟨G.det, G.adjugate.mulVec (-b), hdet, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  · have h := hl1 (G.adjugate.mulVec (-b))
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, abs_mul, abs_neg] at h
    rw [← Finset.mul_sum] at h
    have hbs : 3 * ∑ i, |b i| ≤ 2 * P := by
      rw [← hP, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hb i)
    have hs0 : 0 ≤ ∑ i, |(G.adjugate.mulVec (-b)) i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hd0 : 0 ≤ |G.det| := abs_nonneg _
    nlinarith

def col (d : ZMod n → Bool) (i : ZMod n) : ZMod 3 :=
  ∑ j ∈ univ.filter (fun j : ZMod n => j.val < i.val), ((ex (d j) : ℕ) : ZMod 3)

lemma tot_zero (d : ZMod n → Bool) (hd : 3 ∣ tot d) :
    ∑ j, ((ex (d j) : ℕ) : ZMod 3) = 0 := by
  rw [← Nat.cast_sum]
  obtain ⟨c, hc⟩ := hd
  rw [show (∑ j, ex (d j)) = tot d from rfl, hc]; push_cast
  rw [show (3 : ZMod 3) = 0 from rfl]; simp

lemma col_succ (h1 : 1 < n) (d : ZMod n → Bool) (hd : 3 ∣ tot d) (i : ZMod n) :
    col d (i + 1) = col d i + ((ex (d i) : ℕ) : ZMod 3) := by
  have : Fact (1 < n) := ⟨h1⟩
  have hv : (i + 1).val = (i.val + 1) % n := by rw [ZMod.val_add, ZMod.val_one]
  have hlt := ZMod.val_lt i
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hv
    unfold col
    have hs : univ.filter (fun j : ZMod n => j.val < (i + 1).val) =
        insert i (univ.filter (fun j : ZMod n => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hv]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact Or.inr hj
        · exact Or.inl (ZMod.val_injective n hj)
      · rintro (rfl | hj) <;> omega
    rw [hs, Finset.sum_insert (by simp), add_comm]
  · have he : i.val + 1 = n := by omega
    rw [he, Nat.mod_self] at hv
    unfold col
    have h0 : univ.filter (fun j : ZMod n => j.val < (i + 1).val) = ∅ := by
      ext j; simp [hv]
    have hs : univ.filter (fun j : ZMod n => j.val < i.val) = univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      have := ZMod.val_lt j
      constructor
      · intro hj hji; rw [hji] at hj; omega
      · intro hji
        have : j.val ≠ i.val := fun hh => hji (ZMod.val_injective n hh)
        omega
    rw [h0, hs, Finset.sum_empty, Finset.sum_erase_add _ _ (Finset.mem_univ i), tot_zero d hd]

lemma ex_ne (b : Bool) : ((ex b : ℕ) : ZMod 3) ≠ 0 := by cases b <;> decide

lemma col_proper (h1 : 1 < n) (d : ZMod n → Bool) (hd : 3 ∣ tot d) (i : ZMod n) :
    col d i ≠ col d (i + 1) := by
  rw [col_succ h1 d hd i]; intro h
  apply ex_ne (d i)
  linear_combination -h

lemma corner (h1 : 1 < n) (d : ZMod n → Bool) (hd : 3 ∣ tot d) (i : ZMod n) :
    (if col d (i - 1) = col d (i + 1) then (1 : ℤ) else -1) = -(sg (d (i - 1)) * sg (d i)) := by
  have h2 : col d (i + 1) = col d (i - 1) + ((ex (d (i - 1)) : ℕ) : ZMod 3) +
      ((ex (d i) : ℕ) : ZMod 3) := by
    rw [col_succ h1 d hd i, ← col_succ h1 d hd (i - 1), sub_add_cancel]
  rw [h2]
  generalize col d (i - 1) = c
  cases d (i - 1) <;> cases d i <;> simp [ex, sg] <;> revert c <;> decide

lemma chi_abs (S : Finset (ZMod n)) (d : ZMod n → Bool) : |chi S d| = 1 := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (chi_sq S d) with h | h <;> simp [h]

lemma weights (k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k < n)
    (hP : 0 < ∑ S : Idx n k, (3 : ℤ) ^ S.1.card)
    (H : 2 * (1 + 3 ^ k) * (∑ S : Idx n k, (3 : ℤ) ^ S.1.card) + 2 ≤ 2 ^ n) :
    ∃ w : (ZMod n → Bool) → ℤ, (∀ d, 0 ≤ w d) ∧ 0 < ∑ d ∈ Dset n, w d ∧
      ∀ S : Idx n k, ∑ d ∈ Dset n, w d * chi S.1 d = 0 := by
  set P := ∑ S : Idx n k, (3 : ℤ) ^ S.1.card with hPdef
  set Z : ℤ := ((Dset n).card : ℤ) with hZdef
  let G : Matrix (Idx n k) (Idx n k) ℤ := fun S T => ∑ d ∈ Dset n, chi S.1 d * chi T.1 d
  let b : Idx n k → ℤ := fun S => ∑ d ∈ Dset n, chi S.1 d
  have hZ : 2 ^ n - 2 ≤ 3 * Z := by
    have h := card_D (n := n)
    rcases neg_one_pow_eq_or ℤ n with h' | h' <;> rw [h'] at h <;> linarith
  have hpK : ∀ S : Idx n k, (3 : ℤ) ^ S.1.card ≤ 3 ^ k :=
    fun S => pow_le_pow_right₀ (by norm_num) S.2.2
  have hb : ∀ S : Idx n k, 3 * |b S| ≤ 2 * 3 ^ S.1.card := by
    intro S
    have := gram_bound S.1 ∅ (Finset.nonempty_iff_ne_empty.mp S.2.1)
      (by simp; have := S.2.2; omega)
    simpa [chi_empty] using this
  obtain ⟨Dt, A, hD, hGA, hA⟩ := solve G Z (3 ^ k) P (fun S => 3 ^ S.1.card) b
    (fun S => by simp only [G]; simp_rw [chi_sq]; simp [hZdef])
    (fun S T hST => by
      have hne : S.1 ≠ T.1 := fun h => hST (Subtype.ext h)
      have := gram_bound S.1 T.1 hne (by have := S.2.2; have := T.2.2; omega)
      rw [pow_add] at this; simp only [G]; linarith)
    (fun S => by positivity) hpK rfl hP hb (by nlinarith [pow_pos (by norm_num : (0:ℤ) < 3) k])
  set u : ℤ := if 0 < Dt then 1 else -1 with hu
  have huD : u * Dt = |Dt| := by
    rw [hu]; split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hD)]; ring
  have hu1 : |u| = 1 := by rw [hu]; split_ifs <;> simp
  refine ⟨fun d => u * (Dt + ∑ S, A S * chi S.1 d), ?_, ?_, ?_⟩
  · intro d
    have h1 : |∑ S, A S * chi S.1 d| ≤ ∑ S, |A S| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro S _; rw [abs_mul, chi_abs, mul_one]
    have h2 : |u * ∑ S, A S * chi S.1 d| ≤ |Dt| := by rw [abs_mul, hu1, one_mul]; linarith
    have h3 := neg_abs_le (u * ∑ S, A S * chi S.1 d)
    show 0 ≤ u * (Dt + ∑ S, A S * chi S.1 d)
    rw [mul_add, huD]; linarith
  · have hsplit : ∑ d ∈ Dset n, u * (Dt + ∑ S, A S * chi S.1 d) =
        |Dt| * Z + ∑ S, u * A S * b S := by
      rw [← huD]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [b, Finset.mul_sum, hZdef, Finset.sum_const, nsmul_eq_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro d _; ring
    rw [hsplit]
    have hbZ : ∀ S, |b S| ≤ Z - 1 := by
      intro S
      have := hb S; have := hpK S
      have : (3:ℤ) ^ k ≤ 3 ^ k * P := le_mul_of_one_le_right (by positivity) hP
      nlinarith
    have hsum : |∑ S, u * A S * b S| ≤ |Dt| * (Z - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ S, |u * A S * b S| ≤ ∑ S, |A S| * (Z - 1) := by
            apply Finset.sum_le_sum; intro S _
            rw [abs_mul, abs_mul, hu1, one_mul]
            exact mul_le_mul_of_nonneg_left (hbZ S) (abs_nonneg _)
        _ = (∑ S, |A S|) * (Z - 1) := by rw [Finset.sum_mul]
        _ ≤ |Dt| * (Z - 1) := by
            have : 0 ≤ Z - 1 := le_trans (abs_nonneg _) (hbZ ⟨{0}, by simp, by simp; omega⟩)
            exact mul_le_mul_of_nonneg_right hA this
    have := neg_abs_le (∑ S, u * A S * b S)
    have : 0 < |Dt| := abs_pos.mpr hD
    nlinarith
  · intro T
    have hT := congrFun hGA T
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, G] at hT
    have hsplit : ∑ d ∈ Dset n, u * (Dt + ∑ S, A S * chi S.1 d) * chi T.1 d =
        u * (Dt * b T + ∑ S, (∑ d ∈ Dset n, chi T.1 d * chi S.1 d) * A S) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, b]
      rw [Finset.sum_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro d _; ring
      · apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro d _; ring
    rw [hsplit, hT]; ring

lemma ineqB (k : ℕ) (hk : 3 ≤ k) :
    2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ (8 * k) + 2 * 7 ^ (8 * k) ≤ 14 ^ (8 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have e1 : 2 * (1 + 3 ^ (k + 1)) * 21 ^ (k + 1) * 8 ^ (8 * (k + 1)) ≤
        (14 ^ 8) * (2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ (8 * k)) := by
      have h : 21 * (1 + 3 * 3 ^ k) * 8 ^ 8 ≤ 14 ^ 8 * (1 + 3 ^ k) := by
        have : 21 * (1 + 3 * 3 ^ k) ≤ 63 * (1 + 3 ^ k) := by omega
        calc 21 * (1 + 3 * 3 ^ k) * 8 ^ 8 ≤ 63 * (1 + 3 ^ k) * 8 ^ 8 :=
              Nat.mul_le_mul_right _ this
          _ = (63 * 8 ^ 8) * (1 + 3 ^ k) := by ring
          _ ≤ 14 ^ 8 * (1 + 3 ^ k) := Nat.mul_le_mul_right _ (by norm_num)
      calc 2 * (1 + 3 ^ (k + 1)) * 21 ^ (k + 1) * 8 ^ (8 * (k + 1))
          = (21 * (1 + 3 * 3 ^ k) * 8 ^ 8) * (2 * 21 ^ k * 8 ^ (8 * k)) := by
            rw [show 8 * (k + 1) = 8 * k + 8 by ring, pow_add, pow_succ, pow_succ]; ring
        _ ≤ (14 ^ 8 * (1 + 3 ^ k)) * (2 * 21 ^ k * 8 ^ (8 * k)) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have e2 : 2 * 7 ^ (8 * (k + 1)) ≤ 14 ^ 8 * (2 * 7 ^ (8 * k)) := by
      rw [show 8 * (k + 1) = 8 * k + 8 by ring, pow_add]; nlinarith [pow_pos (by norm_num : 0 < 7) (8 * k)]
    calc _ ≤ 14 ^ 8 * (2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ (8 * k)) + 14 ^ 8 * (2 * 7 ^ (8 * k)) :=
          Nat.add_le_add e1 e2
      _ = 14 ^ 8 * (2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ (8 * k) + 2 * 7 ^ (8 * k)) := by ring
      _ ≤ 14 ^ 8 * 14 ^ (8 * k) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← pow_add]; ring_nf

lemma ineqE (k n : ℕ) (hk : 3 ≤ k) (hn : 8 * k ≤ n) :
    2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ n + 2 * 7 ^ n ≤ 14 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact ineqB k hk
  | succ n _ ih =>
    have eq : 2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ (n + 1) + 2 * 7 ^ (n + 1) =
        8 * (2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ n) + 14 * 7 ^ n := by ring
    rw [eq, pow_succ]
    generalize 2 * (1 + 3 ^ k) * 21 ^ k * 8 ^ n = A at ih ⊢
    generalize 7 ^ n = c at ih ⊢
    generalize 14 ^ n = t at ih ⊢
    omega

lemma binom_bound (k n : ℕ) (hkn : k ≤ n) :
    7 ^ n * (∑ m ∈ range (k + 1), n.choose m * 3 ^ m) ≤ 21 ^ k * 8 ^ n := by
  have h8 : (8 : ℕ) ^ n = ∑ m ∈ range (n + 1), 1 ^ m * 7 ^ (n - m) * n.choose m := by
    rw [show (8 : ℕ) = 1 + 7 from rfl, add_pow]; simp only [Nat.cast_id]
  rw [h8, Finset.mul_sum, Finset.mul_sum]
  calc ∑ m ∈ range (k + 1), 7 ^ n * (n.choose m * 3 ^ m)
      ≤ ∑ m ∈ range (k + 1), 21 ^ k * (1 ^ m * 7 ^ (n - m) * n.choose m) := by
        apply Finset.sum_le_sum; intro m hm
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h7 : 7 ^ n = 7 ^ m * 7 ^ (n - m) := by rw [← pow_add]; congr 1; omega
        have h21 : 21 ^ m ≤ 21 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
        rw [h7, one_pow, one_mul]
        calc 7 ^ m * 7 ^ (n - m) * (n.choose m * 3 ^ m)
            = 21 ^ m * (7 ^ (n - m) * n.choose m) := by
              rw [show (21 : ℕ) = 3 * 7 by rfl, mul_pow]; ring
          _ ≤ 21 ^ k * (7 ^ (n - m) * n.choose m) := Nat.mul_le_mul_right _ h21
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega) (fun _ _ _ => Nat.zero_le _)

lemma L1 (n : ℕ) (hn : 8 ≤ n) : 8 * (1 + 3 * n) + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]; omega

lemma L2a (n : ℕ) (hn : 16 ≤ n) : 150 + 180 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ^ 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]; omega

lemma L2 (n : ℕ) (hn : 16 ≤ n) : 22 + 60 * n + 90 * (n * n) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := L2a n hn
    rw [pow_succ]; nlinarith

lemma Q_ineq (k n : ℕ) (hk : 1 ≤ k) (hn : 8 * k ≤ n) :
    2 * (1 + 3 ^ k) * (∑ m ∈ range (k + 1), n.choose m * 3 ^ m) + 2 ≤ 2 ^ n := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · simp [Finset.sum_range_succ]
    have := L1 n (by omega); linarith
  · simp [Finset.sum_range_succ]
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have := Nat.mul_div_le (n * (n - 1)) 2
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have := L2 n (by omega)
    nlinarith
  · have hb := binom_bound k n (by omega)
    have he := ineqE k n hk3 hn
    have h14 : (14 : ℕ) ^ n = 7 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have hpos : 0 < 7 ^ n := pow_pos (by norm_num) n
    have : 7 ^ n * (2 * (1 + 3 ^ k) * (∑ m ∈ range (k + 1), n.choose m * 3 ^ m) + 2) ≤
        7 ^ n * 2 ^ n := by
      rw [← h14]
      calc 7 ^ n * (2 * (1 + 3 ^ k) * (∑ m ∈ range (k + 1), n.choose m * 3 ^ m) + 2)
          = 2 * (1 + 3 ^ k) * (7 ^ n * (∑ m ∈ range (k + 1), n.choose m * 3 ^ m)) +
              2 * 7 ^ n := by ring
        _ ≤ 2 * (1 + 3 ^ k) * (21 ^ k * 8 ^ n) + 2 * 7 ^ n := by
            have := Nat.mul_le_mul_left (2 * (1 + 3 ^ k)) hb; omega
        _ ≤ 14 ^ n := by rw [← mul_assoc]; exact he
    exact Nat.le_of_mul_le_mul_left this hpos

lemma P_le (k : ℕ) (hkn : k ≤ n) :
    ∑ S : Idx n k, 3 ^ S.1.card ≤ ∑ m ∈ range (k + 1), n.choose m * 3 ^ m := by
  have h1 : ∑ S : Idx n k, 3 ^ S.1.card =
      ∑ S ∈ univ.filter (fun S : Finset (ZMod n) => S.Nonempty ∧ S.card ≤ k), 3 ^ S.card := by
    exact (Finset.sum_subtype (p := fun S : Finset (ZMod n) => S.Nonempty ∧ S.card ≤ k) _
      (fun S => by simp) (fun S => 3 ^ S.card)).symm
  have h2 : ∑ S ∈ univ.filter (fun S : Finset (ZMod n) => S.Nonempty ∧ S.card ≤ k), 3 ^ S.card ≤
      ∑ S ∈ (univ : Finset (ZMod n)).powerset, (if S.card ≤ k then 3 ^ S.card else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_univ]; tauto
    · intros; exact Nat.zero_le _
  have h3 := Finset.sum_powerset_apply_card (fun m => if m ≤ k then 3 ^ m else 0)
    (x := (univ : Finset (ZMod n)))
  rw [h1]; refine h2.trans (le_of_eq ?_)
  rw [h3, Finset.card_univ, ZMod.card]
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem main_aux (k n : ℕ) (hk : 1 ≤ k) (hn : 8 * k ≤ n) :
    ∃ (N : ℕ) (cs : Fin N → ZMod n → Fin 3),
      0 < N ∧
      (∀ m : Fin N, ∀ i : ZMod n, cs m i ≠ cs m (i + 1)) ∧
      ∀ S : Finset (ZMod n), S.Nonempty → S.card ≤ k →
        (Finset.univ : Finset (Fin N)).sum (fun m =>
          S.prod (fun i => if cs m (i - 1) = cs m (i + 1) then (1 : ℤ) else -1)) = 0 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : 1 < n := by omega
  have hPn := P_le (n := n) k (by omega)
  have hQ := Q_ineq k n hk hn
  have H : 2 * (1 + 3 ^ k) * (∑ S : Idx n k, (3 : ℤ) ^ S.1.card) + 2 ≤ 2 ^ n := by
    have : 2 * (1 + 3 ^ k) * (∑ S : Idx n k, 3 ^ S.1.card) + 2 ≤ 2 ^ n := by
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hPn) 2) hQ
    exact_mod_cast this
  have hP : 0 < ∑ S : Idx n k, (3 : ℤ) ^ S.1.card := by
    apply Finset.sum_pos (fun S _ => by positivity)
    exact ⟨⟨{0}, by simp, by simp; omega⟩, Finset.mem_univ _⟩
  obtain ⟨w, hw0, hwpos, hwS⟩ := weights k hk (by omega) hP H
  let ι := (d : {d // d ∈ Dset n}) × Fin (w d.1).toNat
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun m => col (e.symm m).1.1, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hdpos⟩ : ∃ d ∈ Dset n, 0 < w d := by
      by_contra hc; push Not at hc
      have : ∑ d ∈ Dset n, w d ≤ 0 := Finset.sum_nonpos hc
      omega
    exact Fintype.card_pos_iff.mpr ⟨⟨⟨d, hd⟩, ⟨0, Int.lt_toNat.mpr (by simpa using hdpos)⟩⟩⟩
  · intro m i
    exact col_proper h1 _ (Finset.mem_filter.mp (e.symm m).1.2).2 i
  · intro S hS hSk
    have key : ∀ d ∈ Dset n,
        S.prod (fun i => if col d (i - 1) = col d (i + 1) then (1 : ℤ) else -1) = chi S d := by
      intro d hd
      exact Finset.prod_congr rfl (fun i _ => corner h1 d (Finset.mem_filter.mp hd).2 i)
    calc (Finset.univ : Finset (Fin (Fintype.card ι))).sum (fun m =>
          S.prod (fun i => if col (e.symm m).1.1 (i - 1) = col (e.symm m).1.1 (i + 1)
            then (1 : ℤ) else -1))
        = ∑ x : ι, S.prod (fun i => if col x.1.1 (i - 1) = col x.1.1 (i + 1)
            then (1 : ℤ) else -1) :=
          Equiv.sum_comp e.symm (fun x : ι => S.prod (fun i =>
            if col x.1.1 (i - 1) = col x.1.1 (i + 1) then (1 : ℤ) else -1))
      _ = ∑ d : {d // d ∈ Dset n}, w d.1 * chi S d.1 := by
          rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl; intro d _
          show ∑ _y : Fin (w d.1).toNat, S.prod (fun i =>
            if col d.1 (i - 1) = col d.1 (i + 1) then (1 : ℤ) else -1) = _
          rw [key d.1 d.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Int.toNat_of_nonneg (hw0 _)]
      _ = ∑ d ∈ Dset n, w d * chi S d := Finset.sum_coe_sort (Dset n) (fun d => w d * chi S d)
      _ = 0 := hwS ⟨S, hS, hSk⟩

end PEqualNP.Outside.L_lib_7384

theorem PEqualNP.Outside.L_lib_7384 : (∀ (k n : ℕ), 1 ≤ k → 8 * k ≤ n →
  ∃ (N : ℕ) (cs : Fin N → ZMod n → Fin 3),
    0 < N ∧
    (∀ m : Fin N, ∀ i : ZMod n, cs m i ≠ cs m (i + 1)) ∧
    ∀ S : Finset (ZMod n), S.Nonempty → S.card ≤ k →
      (Finset.univ : Finset (Fin N)).sum (fun m =>
        S.prod (fun i => if cs m (i - 1) = cs m (i + 1) then (1 : ℤ) else -1)) = 0) := by
  intro k n hk hn
  exact PEqualNP.Outside.L_lib_7384.main_aux k n hk hn
