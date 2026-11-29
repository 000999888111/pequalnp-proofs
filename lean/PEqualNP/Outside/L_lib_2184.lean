import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2184_aux

private def extBit (σ : ℤ) : Bool := decide (σ = -1)

private lemma rim_add_const (b : Bool) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (if b = true then σ else 0) + (if σ = -1 then (1 : ℤ) else 0) =
      if b = extBit σ then 0 else 1 := by
  rcases hσ with rfl | rfl <;> cases b <;> simp [extBit]

private lemma bool_diff_triangle (a b c : Bool) :
    (if a = c then (0 : ℤ) else 1) ≤
      (if a = b then (0 : ℤ) else 1) + (if b = c then (0 : ℤ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

private lemma trans_le_sum_Ico (f : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (if f a = f b then (0 : ℤ) else 1) ≤
      ∑ i ∈ Finset.Ico a b, if f i = f (i + 1) then (0 : ℤ) else 1 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hle ih =>
    rw [Finset.sum_Ico_succ_top hle]
    exact (bool_diff_triangle (f a) (f m) (f (m + 1))).trans (Int.add_le_add_right ih _)

private def lineCost (M : ℕ) (eL eR : Bool) (f : ℕ → Bool) : ℤ :=
  (if eL = f 0 then (0 : ℤ) else 1) +
  (∑ i ∈ Finset.range (M - 1), if f i = f (i + 1) then (0 : ℤ) else 1) +
  (if f (M - 1) = eR then (0 : ℤ) else 1)

private lemma sum_Ico_partition (g : ℕ → ℤ) (N k d : ℕ) (hN : 0 < N) (hk : 0 < k) (hd : d < k) :
    (∑ i ∈ Finset.Ico 0 d, g i) +
    (∑ q ∈ Finset.range (N - 1), ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), g i) +
    (∑ i ∈ Finset.Ico (k * (N - 1) + d) (k * N - 1), g i) =
      ∑ i ∈ Finset.range (k * N - 1), g i := by
  have hmid : ∀ m : ℕ,
      (∑ i ∈ Finset.Ico 0 d, g i) +
      (∑ q ∈ Finset.range m, ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), g i) =
        ∑ i ∈ Finset.Ico 0 (k * m + d), g i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      exact Finset.sum_Ico_consecutive g (Nat.zero_le _) (by nlinarith)
  rw [hmid (N - 1)]
  have hle : k * (N - 1) + d ≤ k * N - 1 := by
    have h1 : k * N = k * (N - 1) + k := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
    omega
  rw [Finset.sum_Ico_consecutive g (Nat.zero_le _) hle, Nat.Ico_zero_eq_range]

private lemma lineCost_subsample (N k d : ℕ) (hN : 0 < N) (hk : 0 < k) (hd : d < k)
    (eL eR : Bool) (f : ℕ → Bool) :
    lineCost N eL eR (fun q => f (k * q + d)) ≤ lineCost (k * N) eL eR f := by
  unfold lineCost
  have hL : (if eL = f (k * 0 + d) then (0 : ℤ) else 1) ≤
      (if eL = f 0 then (0 : ℤ) else 1) +
        ∑ i ∈ Finset.Ico 0 d, if f i = f (i + 1) then (0 : ℤ) else 1 := by
    have ht := bool_diff_triangle eL (f 0) (f d)
    have hs := trans_le_sum_Ico f (Nat.zero_le d)
    simpa using ht.trans (Int.add_le_add_left hs _)
  have hM : (∑ q ∈ Finset.range (N - 1),
        if f (k * q + d) = f (k * (q + 1) + d) then (0 : ℤ) else 1) ≤
      ∑ q ∈ Finset.range (N - 1),
        ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), if f i = f (i + 1) then (0 : ℤ) else 1 := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact trans_le_sum_Ico f (by nlinarith)
  have hR : (if f (k * (N - 1) + d) = eR then (0 : ℤ) else 1) ≤
      (∑ i ∈ Finset.Ico (k * (N - 1) + d) (k * N - 1), if f i = f (i + 1) then (0 : ℤ) else 1) +
        (if f (k * N - 1) = eR then (0 : ℤ) else 1) := by
    have hle : k * (N - 1) + d ≤ k * N - 1 := by
      have h1 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    have ht := bool_diff_triangle (f (k * (N - 1) + d)) (f (k * N - 1)) eR
    have hs := trans_le_sum_Ico f hle
    exact ht.trans (Int.add_le_add_right hs _)
  have hpart := sum_Ico_partition (fun i => if f i = f (i + 1) then (0 : ℤ) else 1) N k d hN hk hd
  linarith

private lemma sum_range_mul (k N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * N), f i = ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range k, f (k * q + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_range_mul_div (k N : ℕ) (hk : 0 < k) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * N), g (i / k) = (k : ℤ) * ∑ q ∈ Finset.range N, g q := by
  rw [sum_range_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hterm : ∀ r ∈ Finset.range k, g ((k * q + r) / k) = g q := by
    intro r hr
    have hrk : r < k := Finset.mem_range.mp hr
    congr 1
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hrk, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_range_if_succ_lt (M : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range M, (if x + 1 < M then f x else 0) = ∑ x ∈ Finset.range (M - 1), f x := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt : x + 1 < M + 1 := Nat.add_lt_add_right (Finset.mem_range.mp hx) 1
    simp [hlt]

private def crossedStd (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ :=
  if decide (v ∈ U) = decide (w ∈ U) then 0 else 1

private lemma crossedStd_eq (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) :
    (if (v ∈ U ↔ w ∈ U) then (0 : ℤ) else 1) = crossedStd U v w := by
  unfold crossedStd
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp [hv, hw]

private def chargeStd (N k : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  let D := k * N
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  (∑ v ∈ cells,
    ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) +
  ∑ i ∈ Finset.range D,
    ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
     (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
     (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
     (if (0, i) ∈ U then sign 3 (i / k) else 0))

private lemma chargeStd_add_const (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, i < N → sign dir i = 1 ∨ sign dir i = -1) (U : Finset (ℕ × ℕ)) :
    let D := k * N
    let C0 : ℤ := ∑ dir : Fin 4, ∑ q ∈ Finset.range N, if sign dir q = -1 then (1 : ℤ) else 0
    chargeStd N k sign U + (k : ℤ) * C0 =
      (∑ y ∈ Finset.range D, lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
        (fun x => decide ((x, y) ∈ U))) +
      (∑ x ∈ Finset.range D, lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
        (fun y => decide ((x, y) ∈ U))) := by
  intro D C0
  have hC0 : (k : ℤ) * C0 =
      (∑ y ∈ Finset.range D, if sign 3 (y / k) = -1 then (1 : ℤ) else 0) +
      (∑ y ∈ Finset.range D, if sign 1 (y / k) = -1 then (1 : ℤ) else 0) +
      (∑ x ∈ Finset.range D, if sign 0 (x / k) = -1 then (1 : ℤ) else 0) +
      (∑ x ∈ Finset.range D, if sign 2 (x / k) = -1 then (1 : ℤ) else 0) := by
    have h4 : C0 =
        (∑ q ∈ Finset.range N, if sign 3 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 1 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 0 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 2 q = -1 then (1 : ℤ) else 0) := by
      simp only [C0, Fin.sum_univ_four]
      ring
    dsimp only [D]
    rw [h4, mul_add, mul_add, mul_add]
    simp_rw [← sum_range_mul_div k N hk]
  have hcells :
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) =
      (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x, y + 1) ∈ U) then (0 : ℤ) else 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_range_if_succ_lt]
      rfl
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_range_if_succ_lt]
      rfl
  have hrim :
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) =
      (∑ x ∈ Finset.range D, if (x, 0) ∈ U then sign 0 (x / k) else 0) +
      (∑ y ∈ Finset.range D, if (D - 1, y) ∈ U then sign 1 (y / k) else 0) +
      (∑ x ∈ Finset.range D, if (x, D - 1) ∈ U then sign 2 (x / k) else 0) +
      (∑ y ∈ Finset.range D, if (0, y) ∈ U then sign 3 (y / k) else 0) := by
    simp only [Finset.sum_add_distrib]
  have hdivlt : ∀ i ∈ Finset.range D, i / k < N := by
    intro i hi
    exact Nat.div_lt_of_lt_mul (by simpa [D] using Finset.mem_range.mp hi)
  have hpair : ∀ (dir : Fin 4) (P : ℕ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.range D, if P i then sign dir (i / k) else 0) +
      (∑ i ∈ Finset.range D, if sign dir (i / k) = -1 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range D, if decide (P i) = extBit (sign dir (i / k)) then (0 : ℤ) else 1 := by
    intro dir P _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := rim_add_const (decide (P i)) (sign dir (i / k)) (hsign dir (i / k) (hdivlt i hi))
    simpa [decide_eq_true_eq] using h
  have hpair_symm : ∀ (dir : Fin 4) (P : ℕ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.range D, if P i then sign dir (i / k) else 0) +
      (∑ i ∈ Finset.range D, if sign dir (i / k) = -1 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range D, if extBit (sign dir (i / k)) = decide (P i) then (0 : ℤ) else 1 := by
    intro dir P _
    rw [hpair dir P]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : decide (P i) = extBit (sign dir (i / k))
    · simp [h]
    · have h' : extBit (sign dir (i / k)) ≠ decide (P i) := Ne.symm h
      simp [h, h']
  have h0 := hpair_symm 0 (fun x => (x, 0) ∈ U)
  have h1 := hpair 1 (fun y => (D - 1, y) ∈ U)
  have h2 := hpair 2 (fun x => (x, D - 1) ∈ U)
  have h3 := hpair_symm 3 (fun y => (0, y) ∈ U)
  have hrhs1 :
      (∑ y ∈ Finset.range D, lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
        (fun x => decide ((x, y) ∈ U))) =
      (∑ y ∈ Finset.range D, if extBit (sign 3 (y / k)) = decide ((0, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ y ∈ Finset.range D, if decide ((D - 1, y) ∈ U) = extBit (sign 1 (y / k)) then (0 : ℤ) else 1) := by
    simp only [lineCost, Finset.sum_add_distrib]
  have hrhs2 :
      (∑ x ∈ Finset.range D, lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
        (fun y => decide ((x, y) ∈ U))) =
      (∑ x ∈ Finset.range D, if extBit (sign 0 (x / k)) = decide ((x, 0) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x, y + 1) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, if decide ((x, D - 1) ∈ U) = extBit (sign 2 (x / k)) then (0 : ℤ) else 1) := by
    simp only [lineCost, Finset.sum_add_distrib]
  have hch : chargeStd N k sign U =
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) := rfl
  linarith

private lemma chargeStd_lift (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (U0 : Finset (ℕ × ℕ)) (hU0 : U0 ⊆ (Finset.range N) ×ˢ (Finset.range N)) :
    let U := ((Finset.range (k * N)) ×ˢ (Finset.range (k * N))).filter (fun v => (v.1 / k, v.2 / k) ∈ U0)
    chargeStd N k sign U = (k : ℤ) * chargeStd N 1 sign U0 := by
  intro U
  have hmemU : ∀ x y, x < k * N → y < k * N → ((x, y) ∈ U ↔ (x / k, y / k) ∈ U0) := by
    intro x y hx hy
    simp [U, hx, hy]
  have hD1 : (k * N - 1) / k = N - 1 := by
    have h1 : k * N - 1 = k * (N - 1) + (k - 1) := by
      have h2 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  have hhoriz :
      (∑ v ∈ (Finset.range (k * N)) ×ˢ (Finset.range (k * N)),
        if v.1 + 1 < k * N then crossedStd U v (v.1 + 1, v.2) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range N) ×ˢ (Finset.range N),
        if v.1 + 1 < N then crossedStd U0 v (v.1 + 1, v.2) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum]
    rw [sum_range_mul k N]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqN : q < N := Finset.mem_range.mp hq
    rw [Finset.mul_sum]
    have hinner : ∀ dx ∈ Finset.range k,
        (∑ y ∈ Finset.range (k * N),
          if k * q + dx + 1 < k * N then crossedStd U (k * q + dx, y) (k * q + dx + 1, y) else 0) =
        if dx = k - 1 then
          (k : ℤ) * ∑ r ∈ Finset.range N, if q + 1 < N then crossedStd U0 (q, r) (q + 1, r) else 0
        else 0 := by
      intro dx hdx
      have hdxk : dx < k := Finset.mem_range.mp hdx
      by_cases hlast : dx = k - 1
      · rw [if_pos hlast]
        rw [sum_range_mul k N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrN : r < N := Finset.mem_range.mp hr
        have hstep : ∀ dy ∈ Finset.range k,
            (if k * q + dx + 1 < k * N then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx + 1, k * r + dy) else 0) =
            (if q + 1 < N then crossedStd U0 (q, r) (q + 1, r) else 0) := by
          intro dy hdy
          have hdyk : dy < k := Finset.mem_range.mp hdy
          have hadd : k * q + dx + 1 = k * (q + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * q + dx + 1 < k * N ↔ q + 1 < N := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hq1 : q + 1 < N
          · have hlt1 : k * q + dx + 1 < k * N := hlt_iff.mpr hq1
            rw [if_pos hlt1, if_pos hq1]
            unfold crossedStd
            have hm1 : (k * q + dx, k * r + dy) ∈ U ↔ (q, r) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) (by nlinarith),
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            have hm2 : (k * q + dx + 1, k * r + dy) ∈ U ↔ (q + 1, r) ∈ U0 := by
              rw [hmemU _ _ hlt1 (by nlinarith), hadd, Nat.mul_div_right _ hk,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            by_cases h1 : (q, r) ∈ U0 <;> by_cases h2 : (q + 1, r) ∈ U0 <;>
              simp [hm1, hm2, h1, h2]
          · rw [if_neg (mt hlt_iff.mp hq1), if_neg hq1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg hlast]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyD : y < k * N := Finset.mem_range.mp hy
        have hlt1 : k * q + dx + 1 < k * N := by
          have h1 : k * (q + 1) ≤ k * N := Nat.mul_le_mul_left k hqN
          have h2 : k * (q + 1) = k * q + k := by rw [mul_add, mul_one]
          omega
        rw [if_pos hlt1]
        unfold crossedStd
        have hm1 : (k * q + dx, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          rw [hmemU _ _ (by nlinarith) hyD, Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
        have hm2 : (k * q + dx + 1, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          have hdx1 : dx + 1 < k := by omega
          rw [hmemU _ _ hlt1 hyD, show k * q + dx + 1 = k * q + (dx + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdx1, add_zero]
        by_cases h1 : (q, y / k) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hvert :
      (∑ v ∈ (Finset.range (k * N)) ×ˢ (Finset.range (k * N)),
        if v.2 + 1 < k * N then crossedStd U v (v.1, v.2 + 1) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range N) ×ˢ (Finset.range N),
        if v.2 + 1 < N then crossedStd U0 v (v.1, v.2 + 1) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm,
        show (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
            if y + 1 < N then crossedStd U0 (x, y) (x, y + 1) else 0) =
          (∑ y ∈ Finset.range N, ∑ x ∈ Finset.range N,
            if y + 1 < N then crossedStd U0 (x, y) (x, y + 1) else 0) from Finset.sum_comm,
        Finset.mul_sum, sum_range_mul k N]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r < N := Finset.mem_range.mp hr
    rw [Finset.mul_sum]
    have hinner : ∀ dy ∈ Finset.range k,
        (∑ x ∈ Finset.range (k * N),
          if k * r + dy + 1 < k * N then crossedStd U (x, k * r + dy) (x, k * r + dy + 1) else 0) =
        if dy = k - 1 then
          (k : ℤ) * ∑ q ∈ Finset.range N, if r + 1 < N then crossedStd U0 (q, r) (q, r + 1) else 0
        else 0 := by
      intro dy hdy
      have hdyk : dy < k := Finset.mem_range.mp hdy
      by_cases hlast : dy = k - 1
      · rw [if_pos hlast]
        rw [sum_range_mul k N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqN : q < N := Finset.mem_range.mp hq
        have hstep : ∀ dx ∈ Finset.range k,
            (if k * r + dy + 1 < k * N then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx, k * r + dy + 1) else 0) =
            (if r + 1 < N then crossedStd U0 (q, r) (q, r + 1) else 0) := by
          intro dx hdx
          have hdxk : dx < k := Finset.mem_range.mp hdx
          have hadd : k * r + dy + 1 = k * (r + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * r + dy + 1 < k * N ↔ r + 1 < N := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hr1 : r + 1 < N
          · have hlt1 : k * r + dy + 1 < k * N := hlt_iff.mpr hr1
            rw [if_pos hlt1, if_pos hr1]
            unfold crossedStd
            have hm1 : (k * q + dx, k * r + dy) ∈ U ↔ (q, r) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) (by nlinarith),
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            have hm2 : (k * q + dx, k * r + dy + 1) ∈ U ↔ (q, r + 1) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) hlt1, hadd, Nat.mul_div_right _ hk,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
            by_cases h1 : (q, r) ∈ U0 <;> by_cases h2 : (q, r + 1) ∈ U0 <;>
              simp [hm1, hm2, h1, h2]
          · rw [if_neg (mt hlt_iff.mp hr1), if_neg hr1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg hlast]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxD : x < k * N := Finset.mem_range.mp hx
        have hlt1 : k * r + dy + 1 < k * N := by
          have h1 : k * (r + 1) ≤ k * N := Nat.mul_le_mul_left k hrN
          have h2 : k * (r + 1) = k * r + k := by rw [mul_add, mul_one]
          omega
        rw [if_pos hlt1]
        unfold crossedStd
        have hm1 : (x, k * r + dy) ∈ U ↔ (x / k, r) ∈ U0 := by
          rw [hmemU _ _ hxD (by nlinarith), Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
        have hm2 : (x, k * r + dy + 1) ∈ U ↔ (x / k, r) ∈ U0 := by
          have hdy1 : dy + 1 < k := by omega
          rw [hmemU _ _ hxD hlt1, show k * r + dy + 1 = k * r + (dy + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdy1, add_zero]
        by_cases h1 : (x / k, r) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hrim :
      (∑ i ∈ Finset.range (k * N),
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (k * N - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, k * N - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) =
      (k : ℤ) * (∑ i ∈ Finset.range N,
        ((if (i, 0) ∈ U0 then sign 0 (i / 1) else 0) +
         (if (N - 1, i) ∈ U0 then sign 1 (i / 1) else 0) +
         (if (i, N - 1) ∈ U0 then sign 2 (i / 1) else 0) +
         (if (0, i) ∈ U0 then sign 3 (i / 1) else 0))) := by
    have heq : ∀ i ∈ Finset.range (k * N),
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (k * N - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, k * N - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0)) =
        ((if (i / k, 0) ∈ U0 then sign 0 (i / k) else 0) +
         (if (N - 1, i / k) ∈ U0 then sign 1 (i / k) else 0) +
         (if (i / k, N - 1) ∈ U0 then sign 2 (i / k) else 0) +
         (if (0, i / k) ∈ U0 then sign 3 (i / k) else 0)) := by
      intro i hi
      have hiD : i < k * N := Finset.mem_range.mp hi
      have h0D : 0 < k * N := by nlinarith
      have hDm1 : k * N - 1 < k * N := by omega
      have m0 : (i, 0) ∈ U ↔ (i / k, 0) ∈ U0 := by
        rw [hmemU i 0 hiD h0D, Nat.zero_div]
      have m1 : (k * N - 1, i) ∈ U ↔ (N - 1, i / k) ∈ U0 := by
        rw [hmemU (k * N - 1) i hDm1 hiD, hD1]
      have m2 : (i, k * N - 1) ∈ U ↔ (i / k, N - 1) ∈ U0 := by
        rw [hmemU i (k * N - 1) hiD hDm1, hD1]
      have m3 : (0, i) ∈ U ↔ (0, i / k) ∈ U0 := by
        rw [hmemU 0 i h0D hiD, Nat.zero_div]
      simp only [m0, m1, m2, m3]
    rw [Finset.sum_congr rfl heq]
    have hmul := sum_range_mul_div k N hk (fun q =>
      (if (q, 0) ∈ U0 then sign 0 q else 0) +
      (if (N - 1, q) ∈ U0 then sign 1 q else 0) +
      (if (q, N - 1) ∈ U0 then sign 2 q else 0) +
      (if (0, q) ∈ U0 then sign 3 q else 0))
    simpa [Nat.div_one] using hmul
  unfold chargeStd
  dsimp only
  rw [one_mul, Finset.sum_add_distrib, hhoriz, hvert, hrim]
  conv_rhs => rw [Finset.sum_add_distrib]
  ring

private lemma block_coord_unique {s b l : ℕ} (hb : 0 < b) (_hl : 2 ≤ l)
    {a1 a2 : Fin s} {x1 x2 : ℕ} (hx1 : x1 < l) (hx2 : x2 < l)
    (heq : a1.val * (b + l) + b + x1 = a2.val * (b + l) + b + x2) :
    a1 = a2 := by
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (a1.val + 1) * (b + l) ≤ a2.val * (b + l) := Nat.mul_le_mul_right _ hlt
    nlinarith
  · have h1 : (a2.val + 1) * (b + l) ≤ a1.val * (b + l) := Nat.mul_le_mul_right _ hgt
    nlinarith

private lemma main_proof (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, i < s * (b + l) + b → sign dir i = 1 ∨ sign dir i = -1) :
    let p := b + l
    let F := Fin s × Fin s
    let N := s * p + b
    ∃ A : Finset F → ℤ, ∀ k : ℕ, 0 < k →
      let D := k * N
      let side := k * l
      let loc := fun a : F => (k * (a.1.val * p + b), k * (a.2.val * p + b))
      let cells := (Finset.range D) ×ˢ (Finset.range D)
      let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
        ∀ x < side, ∀ y < side, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
      let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
      ∀ S : Finset F, ∃ U, region U ∧ holes U = S ∧ chargeStd N k sign U = (k : ℤ) * A S ∧
        ∀ V, region V → holes V = S → (k : ℤ) * A S ≤ chargeStd N k sign V := by
  intro p F N
  have hN : 0 < N := by dsimp only [N]; omega
  let cells1 := (Finset.range N) ×ˢ (Finset.range N)
  let loc1 : F → ℕ × ℕ := fun a => (a.1.val * p + b, a.2.val * p + b)
  let reg1 : Finset (ℕ × ℕ) → Prop := fun U => U ⊆ cells1 ∧ ∀ a : F,
    ∀ x < l, ∀ y < l, ((loc1 a).1 + x, (loc1 a).2 + y) ∈ U ↔ loc1 a ∈ U
  let holes1 : Finset (ℕ × ℕ) → Finset F := fun U => Finset.univ.filter (fun a : F => loc1 a ∈ U)
  have hloc1_lt : ∀ (a : F) (x y : ℕ), x < l → y < l →
      (loc1 a).1 + x < N ∧ (loc1 a).2 + y < N := by
    intro a x y hx hy
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    dsimp only [loc1, N, p] at *
    constructor <;> nlinarith
  have hex_coarse : ∀ S : Finset F, ∃ U0 : Finset (ℕ × ℕ),
      reg1 U0 ∧ holes1 U0 = S ∧
        ∀ V0 : Finset (ℕ × ℕ), reg1 V0 → holes1 V0 = S →
          chargeStd N 1 sign U0 ≤ chargeStd N 1 sign V0 := by
    intro S
    let cand : Finset (Finset (ℕ × ℕ)) :=
      cells1.powerset.filter (fun U => reg1 U ∧ holes1 U = S)
    have hne : cand.Nonempty := by
      let U_S : Finset (ℕ × ℕ) :=
        cells1.filter (fun v => ∃ a ∈ S,
          (loc1 a).1 ≤ v.1 ∧ v.1 < (loc1 a).1 + l ∧
          (loc1 a).2 ≤ v.2 ∧ v.2 < (loc1 a).2 + l)
      have hmem_sq : ∀ (a : F) (x y : ℕ), x < l → y < l →
          (((loc1 a).1 + x, (loc1 a).2 + y) ∈ U_S ↔ a ∈ S) := by
        intro a x y hx hy
        have hlt := hloc1_lt a x y hx hy
        simp only [U_S, Finset.mem_filter, cells1, Finset.mem_product, Finset.mem_range,
                   hlt.1, hlt.2, and_self, true_and]
        constructor
        · rintro ⟨a', ha', h1, h2, h3, h4⟩
          have hx' : (loc1 a).1 + x - (loc1 a').1 < l := by omega
          have hy' : (loc1 a).2 + y - (loc1 a').2 < l := by omega
          have heq1 : a.1.val * (b + l) + b + x =
              a'.1.val * (b + l) + b + ((loc1 a).1 + x - (loc1 a').1) := by
            dsimp only [loc1, p] at h1 h2 ⊢; omega
          have heq2 : a.2.val * (b + l) + b + y =
              a'.2.val * (b + l) + b + ((loc1 a).2 + y - (loc1 a').2) := by
            dsimp only [loc1, p] at h3 h4 ⊢; omega
          have h1' := block_coord_unique hb hl hx hx' heq1
          have h2' := block_coord_unique hb hl hy hy' heq2
          have haeq : a = a' := Prod.ext h1' h2'
          rwa [haeq]
        · intro ha
          exact ⟨a, ha, by omega, by omega, by omega, by omega⟩
      refine ⟨U_S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩⟩
      · refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
        have h0 := hmem_sq a 0 0 (by omega) (by omega)
        have hxy := hmem_sq a x y hx hy
        simp only [add_zero] at h0
        exact hxy.trans h0.symm
      · ext a
        simp only [holes1, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 := hmem_sq a 0 0 (by omega) (by omega)
        simpa only [add_zero] using h0
    obtain ⟨U0, hU0mem, hU0min⟩ := Finset.exists_min_image cand (chargeStd N 1 sign) hne
    have hU0 := (Finset.mem_filter.mp hU0mem).2
    refine ⟨U0, hU0.1, hU0.2, fun V0 hregV0 hholV0 => ?_⟩
    exact hU0min V0 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hregV0.1, hregV0, hholV0⟩)
  let A : Finset F → ℤ := fun S => chargeStd N 1 sign (Classical.choose (hex_coarse S))
  refine ⟨A, fun k hk => ?_⟩
  intro D side loc cells region holes S
  let U0 := Classical.choose (hex_coarse S)
  have hU0 := Classical.choose_spec (hex_coarse S)
  have hAS : A S = chargeStd N 1 sign U0 := rfl
  let U := cells.filter (fun v => (v.1 / k, v.2 / k) ∈ U0)
  have hU_reg : region U := by
    refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
    have hlt_xy : (loc a).1 + x < D ∧ (loc a).2 + y < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p, side] at *
      constructor <;> nlinarith
    have hlt_0 : (loc a).1 < D ∧ (loc a).2 < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p] at *
      constructor <;> nlinarith
    simp only [U, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range,
               hlt_xy.1, hlt_xy.2, hlt_0.1, hlt_0.2, and_self, true_and]
    have hdx : ((loc a).1 + x) / k = (loc1 a).1 + x / k := by
      dsimp only [loc, loc1]
      exact Nat.mul_add_div hk _ _
    have hdy : ((loc a).2 + y) / k = (loc1 a).2 + y / k := by
      dsimp only [loc, loc1]
      exact Nat.mul_add_div hk _ _
    have hx' : x / k < l := Nat.div_lt_of_lt_mul (by simpa [side] using hx)
    have hy' : y / k < l := Nat.div_lt_of_lt_mul (by simpa [side] using hy)
    have h0x : (loc a).1 / k = (loc1 a).1 := Nat.mul_div_right _ hk
    have h0y : (loc a).2 / k = (loc1 a).2 := Nat.mul_div_right _ hk
    rw [hdx, hdy, h0x, h0y]
    exact hU0.1.2 a (x / k) hx' (y / k) hy'
  have hU_hol : holes U = S := by
    rw [← hU0.2.1]
    ext a
    have hlt_0 : (loc a).1 < D ∧ (loc a).2 < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p] at *
      constructor <;> nlinarith
    simp only [holes, holes1, U, Finset.mem_filter, Finset.mem_univ, true_and,
               cells, Finset.mem_product, Finset.mem_range, hlt_0.1, hlt_0.2, and_self]
    have h0x : (loc a).1 / k = (loc1 a).1 := Nat.mul_div_right _ hk
    have h0y : (loc a).2 / k = (loc1 a).2 := Nat.mul_div_right _ hk
    rw [h0x, h0y]
  have hU_ch : chargeStd N k sign U = (k : ℤ) * A S := by
    rw [hAS]
    exact chargeStd_lift N k hN hk sign U0 hU0.1.1
  refine ⟨U, hU_reg, hU_hol, hU_ch, fun V hVreg hVhol => ?_⟩
  let C0 : ℤ := ∑ dir : Fin 4, ∑ q ∈ Finset.range N, if sign dir q = -1 then (1 : ℤ) else 0
  let slice : ℕ → ℕ → Finset (ℕ × ℕ) := fun dx dy =>
    cells1.filter (fun v => (k * v.1 + dx, k * v.2 + dy) ∈ V)
  have hslice_bound : ∀ dx ∈ Finset.range k, ∀ dy ∈ Finset.range k,
      A S ≤ chargeStd N 1 sign (slice dx dy) := by
    intro dx hdx dy hdy
    have hdxk : dx < k := Finset.mem_range.mp hdx
    have hdyk : dy < k := Finset.mem_range.mp hdy
    have hreg_sl : reg1 (slice dx dy) := by
      refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
      have hlt := hloc1_lt a x y hx hy
      have hlt0 := hloc1_lt a 0 0 (by omega) (by omega)
      simp only [add_zero] at hlt0
      simp only [slice, Finset.mem_filter, cells1, Finset.mem_product, Finset.mem_range,
                 hlt.1, hlt.2, hlt0.1, hlt0.2, and_self, true_and]
      have hx1 : k * ((loc1 a).1 + x) + dx = (loc a).1 + (k * x + dx) := by
        dsimp only [loc, loc1]; ring
      have hy1 : k * ((loc1 a).2 + y) + dy = (loc a).2 + (k * y + dy) := by
        dsimp only [loc, loc1]; ring
      have hxb : k * x + dx < side := by dsimp only [side]; nlinarith
      have hyb : k * y + dy < side := by dsimp only [side]; nlinarith
      have hdx_s : dx < side := by dsimp only [side]; nlinarith
      have hdy_s : dy < side := by dsimp only [side]; nlinarith
      rw [hx1, hy1]
      exact (hVreg.2 a (k * x + dx) hxb (k * y + dy) hyb).trans (hVreg.2 a dx hdx_s dy hdy_s).symm
    have hhol_sl : holes1 (slice dx dy) = S := by
      rw [← hVhol]
      ext a
      have hlt0 := hloc1_lt a 0 0 (by omega) (by omega)
      simp only [add_zero] at hlt0
      simp only [holes1, holes, slice, Finset.mem_filter, Finset.mem_univ, true_and,
                 cells1, Finset.mem_product, Finset.mem_range, hlt0.1, hlt0.2, and_self]
      have hdx_s : dx < side := by dsimp only [side]; nlinarith
      have hdy_s : dy < side := by dsimp only [side]; nlinarith
      exact hVreg.2 a dx hdx_s dy hdy_s
    exact hU0.2.2 (slice dx dy) hreg_sl hhol_sl
  have hsum_le :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (A S + C0)) ≤
      ∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0) := by
    refine Finset.sum_le_sum fun dx hdx => Finset.sum_le_sum fun dy hdy => ?_
    linarith [hslice_bound dx hdx dy hdy]
  have hlhs :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (A S + C0)) =
        (k : ℤ) * ((k : ℤ) * (A S + C0)) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hslice_expand : ∀ dx ∈ Finset.range k, ∀ dy ∈ Finset.range k,
      chargeStd N 1 sign (slice dx dy) + C0 ≤
        (∑ r ∈ Finset.range N,
          lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
            (fun x => decide ((x, k * r + dy) ∈ V))) +
        (∑ q ∈ Finset.range N,
          lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
            (fun y => decide ((k * q + dx, y) ∈ V))) := by
    intro dx hdx dy hdy
    have hdxk : dx < k := Finset.mem_range.mp hdx
    have hdyk : dy < k := Finset.mem_range.mp hdy
    have hexp := chargeStd_add_const N 1 hN Nat.zero_lt_one sign hsign (slice dx dy)
    simp only [one_mul, Nat.cast_one, Nat.div_one] at hexp
    rw [hexp]
    refine Int.add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun r hr => ?_
      have hrN : r < N := Finset.mem_range.mp hr
      have hdiv : (k * r + dy) / k = r := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
      rw [hdiv]
      have hfun : (fun q => decide ((q, r) ∈ slice dx dy)) =
          (fun q => decide ((k * q + dx, k * r + dy) ∈ V)) := by
        funext q
        by_cases hqN : q < N
        · simp [slice, cells1, hqN, hrN]
        · have hnotV : (k * q + dx, k * r + dy) ∉ V := by
            intro hm
            have hcell := hVreg.1 hm
            simp only [cells, Finset.mem_product, Finset.mem_range, D] at hcell
            have hge : k * N ≤ k * q := Nat.mul_le_mul_left k (Nat.le_of_not_lt hqN)
            omega
          simp [slice, cells1, hqN, hnotV]
      have hle := lineCost_subsample N k dx hN hk hdxk (extBit (sign 3 r)) (extBit (sign 1 r))
        (fun x => decide ((x, k * r + dy) ∈ V))
      simpa only [hfun] using hle
    · refine Finset.sum_le_sum fun q hq => ?_
      have hqN : q < N := Finset.mem_range.mp hq
      have hdiv : (k * q + dx) / k = q := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
      rw [hdiv]
      have hfun : (fun r => decide ((q, r) ∈ slice dx dy)) =
          (fun r => decide ((k * q + dx, k * r + dy) ∈ V)) := by
        funext r
        by_cases hrN : r < N
        · simp [slice, cells1, hqN, hrN]
        · have hnotV : (k * q + dx, k * r + dy) ∉ V := by
            intro hm
            have hcell := hVreg.1 hm
            simp only [cells, Finset.mem_product, Finset.mem_range, D] at hcell
            have hge : k * N ≤ k * r := Nat.mul_le_mul_left k (Nat.le_of_not_lt hrN)
            omega
          simp [slice, cells1, hrN, hnotV]
      have hle := lineCost_subsample N k dy hN hk hdyk (extBit (sign 0 q)) (extBit (sign 2 q))
        (fun y => decide ((k * q + dx, y) ∈ V))
      simpa only [hfun] using hle
  have hrhs_le :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0)) ≤
        (k : ℤ) * (chargeStd N k sign V + (k : ℤ) * C0) := by
    have h1 :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0)) ≤
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) +
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun dx hdx => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun dy hdy => hslice_expand dx hdx dy hdy
    have hH :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) =
        (k : ℤ) * ∑ y ∈ Finset.range D,
          lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
            (fun x => decide ((x, y) ∈ V)) := by
      have hswap :
          (∑ dy ∈ Finset.range k, ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) =
          ∑ y ∈ Finset.range D,
            lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
              (fun x => decide ((x, y) ∈ V)) := by
        rw [Finset.sum_comm]
        symm
        exact sum_range_mul k N (fun y =>
          lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
            (fun x => decide ((x, y) ∈ V)))
      rw [Finset.sum_congr rfl (fun _ _ => hswap), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hV :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) =
        (k : ℤ) * ∑ x ∈ Finset.range D,
          lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
            (fun y => decide ((x, y) ∈ V)) := by
      rw [Finset.sum_comm]
      have hswap :
          (∑ dx ∈ Finset.range k, ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) =
          ∑ x ∈ Finset.range D,
            lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
              (fun y => decide ((x, y) ∈ V)) := by
        rw [Finset.sum_comm]
        symm
        exact sum_range_mul k N (fun x =>
          lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
            (fun y => decide ((x, y) ∈ V)))
      rw [Finset.sum_congr rfl (fun _ _ => hswap), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hH, hV, ← mul_add, ← chargeStd_add_const N k hN hk sign hsign V] at h1
    exact h1
  have hfinal : (k : ℤ) * ((k : ℤ) * (A S + C0)) ≤ (k : ℤ) * (chargeStd N k sign V + (k : ℤ) * C0) :=
    hlhs ▸ hsum_le.trans hrhs_le
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  nlinarith

private lemma ite_congr_inst {α : Type*} {P : Prop} (h1 h2 : Decidable P) (a b : α) :
    @ite α P h1 a b = @ite α P h2 a b := by
  by_cases h : P <;> simp [h]

private lemma filter_univ_eq {α : Type*}
    (instF1 instF2 : Fintype α) (p q : α → Prop) (hp : DecidablePred p) (hq : DecidablePred q)
    (h : ∀ x : α, p x ↔ q x) :
    @Finset.filter α p hp (@Finset.univ α instF1) =
      @Finset.filter α q hq (@Finset.univ α instF2) := by
  ext x
  simp only [Finset.mem_filter, @Finset.mem_univ _ instF1, @Finset.mem_univ _ instF2, true_and]
  exact h x

end PEqualNP.Outside.L_lib_2184_aux

theorem PEqualNP.Outside.L_lib_2184 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let F := Fin s × Fin s
  ∀ sign : Fin 4 → Nat → Int,
    (∀ dir i, i < s*p+b → sign dir i = 1 ∨ sign dir i = -1) →
    ∃ A : Finset F → Int, ∀ k : Nat, 0 < k →
      let D := k*(s*p+b)
      let side := k*l
      let loc := fun a : F => (k*(a.1.val*p+b), k*(a.2.val*p+b))
      let cells := (Finset.range D) ×ˢ (Finset.range D)
      let region := fun (U : Finset (Nat × Nat)) => U ⊆ cells ∧ ∀ a : F,
        ∀ x < side, ∀ y < side, ((loc a).1+x,(loc a).2+y) ∈ U ↔ loc a ∈ U
      let holes := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun a : F => loc a ∈ U)
      let crossed := fun (U : Finset (Nat × Nat)) (v w : Nat × Nat) =>
        if (v ∈ U ↔ w ∈ U) then (0 : Int) else 1
      let charge := fun U : Finset (Nat × Nat) => (∑ v ∈ cells,
        ((if v.1+1 < D then crossed U v (v.1+1,v.2) else 0) +
         (if v.2+1 < D then crossed U v (v.1,v.2+1) else 0))) +
        ∑ i ∈ Finset.range D,
          ((if (i,0) ∈ U then sign 0 (i/k) else 0) +
           (if (D-1,i) ∈ U then sign 1 (i/k) else 0) +
           (if (i,D-1) ∈ U then sign 2 (i/k) else 0) +
           (if (0,i) ∈ U then sign 3 (i/k) else 0))
      ∀ S, ∃ U, region U ∧ holes U = S ∧ charge U = (k : Int)*A S ∧
        ∀ V, region V → holes V = S → (k : Int)*A S ≤ charge V) := by
  dsimp only
  intro s b l hs hb hl sign hsign
  obtain ⟨A, hA⟩ := PEqualNP.Outside.L_lib_2184_aux.main_proof s b l hs hb hl sign hsign
  dsimp only at hA
  refine ⟨A, fun k hk S => ?_⟩
  obtain ⟨U, hUreg, hUhol, hUch, hUmin⟩ := hA k hk S
  have hhol_eq : ∀ W : Finset (ℕ × ℕ),
      @Finset.filter (Fin s × Fin s) (fun a => (k * (a.1.val * (b + l) + b), k * (a.2.val * (b + l) + b)) ∈ W)
        (fun _ => Classical.propDecidable _)
        (@Finset.univ (Fin s × Fin s) _) =
      (Finset.univ : Finset (Fin s × Fin s)).filter
        (fun a => (k * (a.1.val * (b + l) + b), k * (a.2.val * (b + l) + b)) ∈ W) := fun W =>
    PEqualNP.Outside.L_lib_2184_aux.filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
  have hch_eq : ∀ W : Finset (ℕ × ℕ),
      (∑ v ∈ Finset.range (k * (s * (b + l) + b)) ×ˢ Finset.range (k * (s * (b + l) + b)),
        ((@ite ℤ (v.1 + 1 < k * (s * (b + l) + b)) (Classical.propDecidable _)
            (@ite ℤ (v ∈ W ↔ (v.1 + 1, v.2) ∈ W) (Classical.propDecidable _) 0 1) 0) +
         (@ite ℤ (v.2 + 1 < k * (s * (b + l) + b)) (Classical.propDecidable _)
            (@ite ℤ (v ∈ W ↔ (v.1, v.2 + 1) ∈ W) (Classical.propDecidable _) 0 1) 0))) +
      (∑ i ∈ Finset.range (k * (s * (b + l) + b)),
        ((@ite ℤ ((i, 0) ∈ W) (Classical.propDecidable _) (sign 0 (i / k)) 0) +
         (@ite ℤ ((k * (s * (b + l) + b) - 1, i) ∈ W) (Classical.propDecidable _) (sign 1 (i / k)) 0) +
         (@ite ℤ ((i, k * (s * (b + l) + b) - 1) ∈ W) (Classical.propDecidable _) (sign 2 (i / k)) 0) +
         (@ite ℤ ((0, i) ∈ W) (Classical.propDecidable _) (sign 3 (i / k)) 0))) =
      PEqualNP.Outside.L_lib_2184_aux.chargeStd (s * (b + l) + b) k sign W := by
    intro W
    unfold PEqualNP.Outside.L_lib_2184_aux.chargeStd
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      · rw [PEqualNP.Outside.L_lib_2184_aux.ite_congr_inst _ (inferInstance)]
        congr 1
        rw [PEqualNP.Outside.L_lib_2184_aux.ite_congr_inst _ (inferInstance)]
        exact PEqualNP.Outside.L_lib_2184_aux.crossedStd_eq W v (v.1 + 1, v.2)
      · rw [PEqualNP.Outside.L_lib_2184_aux.ite_congr_inst _ (inferInstance)]
        congr 1
        rw [PEqualNP.Outside.L_lib_2184_aux.ite_congr_inst _ (inferInstance)]
        exact PEqualNP.Outside.L_lib_2184_aux.crossedStd_eq W v (v.1, v.2 + 1)
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PEqualNP.Outside.L_lib_2184_aux.ite_congr_inst (Classical.propDecidable _) inferInstance]
  refine ⟨U, hUreg, ?_, ?_, fun V hVreg hVhol => ?_⟩
  · exact (hhol_eq U).trans hUhol
  · exact (hch_eq U).trans hUch
  · rw [hch_eq V]
    exact hUmin V hVreg ((hhol_eq V).symm.trans hVhol)
