import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1727

def matMul {α : Type*} [Fintype α] (P Q : α → α → ℝ) (x y : α) : ℝ :=
  ∑ z : α, P x z * Q z y

def matPow {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => matMul (matPow P m) P x y

lemma matMul_nonneg {α : Type*} [Fintype α] {P Q : α → α → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y) (x y : α) :
    0 ≤ matMul P Q x y :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hP x z) (hQ z y)

lemma matMul_symm {α : Type*} [Fintype α] {P : α → α → ℝ}
    (hP : ∀ x y, P x y = P y x) (x y : α) :
    matMul P P x y = matMul P P y x := by
  simp only [matMul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hP x z, hP z y, mul_comm]

lemma matMul_row_sum {α : Type*} [Fintype α] {P Q : α → α → ℝ}
    (hP : ∀ x, ∑ y, P x y = 1) (hQ : ∀ x, ∑ y, Q x y = 1) (x : α) :
    ∑ y, matMul P Q x y = 1 := by
  simp only [matMul]
  rw [Finset.sum_comm]
  calc ∑ z, ∑ y, P x z * Q z y
      = ∑ z, P x z * ∑ y, Q z y := Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ z, P x z * 1 := Finset.sum_congr rfl fun z _ => by rw [hQ z]
    _ = 1 := by simp [hP x]

lemma matMul_assoc {α : Type*} [Fintype α] (P Q R : α → α → ℝ) (x y : α) :
    matMul (matMul P Q) R x y = matMul P (matMul Q R) x y := by
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

lemma matPow_add {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ) (m n : ℕ) :
    matPow P (m + n) = matMul (matPow P m) (matPow P n) := by
  induction n with
  | zero =>
    funext x y
    simp only [Nat.add_zero, matMul, matPow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  | succ n ih =>
    funext x y
    show matMul (matPow P (m + n)) P x y = matMul (matPow P m) (matMul (matPow P n) P) x y
    rw [ih, matMul_assoc]

lemma cs_step {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hPsymm : ∀ x y, P x y = P y x) (A B : Finset α) :
    (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 2 ≤ (A.card : ℝ) * ∑ y1 ∈ B, ∑ y2 ∈ B, matMul P P y1 y2 := by
  have h1 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 2 ≤
      (∑ _x ∈ A, (1 : ℝ) ^ 2) * ∑ x ∈ A, (∑ y ∈ B, P x y) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun x => ∑ y ∈ B, P x y)
  have h2 : ∑ x ∈ A, (∑ y ∈ B, P x y) ^ 2 ≤ ∑ x : α, (∑ y ∈ B, P x y) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have h3 : ∑ x : α, (∑ y ∈ B, P x y) ^ 2 = ∑ y1 ∈ B, ∑ y2 ∈ B, matMul P P y1 y2 := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, matMul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hPsymm x y1, mul_comm]
  have hcard : ∑ _x ∈ A, (1 : ℝ) ^ 2 = (A.card : ℝ) := by simp
  rw [hcard] at h1
  calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 2
      ≤ (A.card : ℝ) * ∑ x ∈ A, (∑ y ∈ B, P x y) ^ 2 := h1
    _ ≤ (A.card : ℝ) * ∑ x : α, (∑ y ∈ B, P x y) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = (A.card : ℝ) * ∑ y1 ∈ B, ∑ y2 ∈ B, matMul P P y1 y2 := by rw [h3]

lemma mass_pow128_bound {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
    (hPnn : ∀ x y, 0 ≤ P x y) (hPsymm : ∀ x y, P x y = P y x)
    (A B : Finset α) (M : ℝ) (hM : ∀ x y, matPow P 128 x y ≤ M) :
    (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 128 ≤
      (A.card : ℝ) ^ 64 * (B.card : ℝ) ^ 63 * ((B.card : ℝ) ^ 2 * M) := by
  have hpow_symm : ∀ m x y, matPow P m x y = matPow P m y x := by
    intro m
    induction m with
    | zero => intro x y; simp only [matPow]; by_cases h : x = y <;> simp [h, eq_comm]
    | succ m ih =>
      intro x y
      have hcomm : matMul (matPow P m) P = matMul P (matPow P m) := by
        have h1 := matPow_add P m 1
        have h2 := matPow_add P 1 m
        rw [add_comm] at h1
        have h1p : matPow P 1 = P := by
          funext a b
          simp only [matPow, matMul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
        rw [h1p] at h1 h2
        exact h1.symm.trans h2
      show matMul (matPow P m) P x y = matMul (matPow P m) P y x
      conv_lhs => rw [hcomm]
      simp only [matMul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hPsymm x z, ih z y, mul_comm]
  have hpow_nn : ∀ m x y, 0 ≤ matPow P m x y := by
    intro m
    induction m with
    | zero => intro x y; simp only [matPow]; split_ifs <;> norm_num
    | succ m ih => intro x y; exact matMul_nonneg ih hPnn x y
  let f (m : ℕ) : ℝ := ∑ x ∈ B, ∑ y ∈ B, matPow P m x y
  have hf_nn : ∀ m, 0 ≤ f m := fun m =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hpow_nn m x y
  have hstep : ∀ m, (f m) ^ 2 ≤ (B.card : ℝ) * f (2 * m) := by
    intro m
    have h := cs_step (matPow P m) (hpow_symm m) B B
    have heq : matMul (matPow P m) (matPow P m) = matPow P (2 * m) := by
      rw [two_mul, matPow_add]
    simpa only [f, heq] using h
  have h0 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 2 ≤ (A.card : ℝ) * f 2 := by
    have h := cs_step P hPsymm A B
    have heq : matMul P P = matPow P 2 := by
      have h1p : matPow P 1 = P := by
        funext a b
        simp only [matPow, matMul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      rw [show (2 : ℕ) = 1 + 1 by rfl, matPow_add, h1p]
    simpa only [f, heq] using h
  have h1 := hstep 2
  have h2 := hstep 4
  have h3 := hstep 8
  have h4 := hstep 16
  have h5 := hstep 32
  have h6 := hstep 64
  have h128 : f 128 ≤ (B.card : ℝ) ^ 2 * M := by
    calc f 128
        ≤ ∑ _x ∈ B, ∑ _y ∈ B, M :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hM x y
      _ = (B.card : ℝ) ^ 2 * M := by simp [sq, mul_assoc]
  have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ x ∈ A, ∑ y ∈ B, P x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hPnn x y
  have step_pow : ∀ {u v c : ℝ} (n : ℕ), 0 ≤ u → 0 ≤ v → u ≤ c * v → u ^ 2 ≤ c ^ 2 * v ^ 2 := by
    intro u v c _ hu _ huv
    calc u ^ 2 ≤ (c * v) ^ 2 := pow_le_pow_left₀ hu huv 2
      _ = c ^ 2 * v ^ 2 := mul_pow c v 2
  have e2 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 4 ≤ (A.card : ℝ) ^ 2 * (B.card : ℝ) * f 4 := by
    calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 4
        = ((∑ x ∈ A, ∑ y ∈ B, P x y) ^ 2) ^ 2 := by ring
      _ ≤ ((A.card : ℝ) * f 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h0 2
      _ = (A.card : ℝ) ^ 2 * (f 2) ^ 2 := mul_pow _ _ 2
      _ ≤ (A.card : ℝ) ^ 2 * ((B.card : ℝ) * f 4) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (A.card : ℝ) ^ 2 * (B.card : ℝ) * f 4 := by ring
  have e3 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 8 ≤ (A.card : ℝ) ^ 4 * (B.card : ℝ) ^ 3 * f 8 := by
    calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 8
        = ((∑ x ∈ A, ∑ y ∈ B, P x y) ^ 4) ^ 2 := by ring
      _ ≤ ((A.card : ℝ) ^ 2 * (B.card : ℝ) * f 4) ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
      _ = (A.card : ℝ) ^ 4 * (B.card : ℝ) ^ 2 * (f 4) ^ 2 := by ring
      _ ≤ (A.card : ℝ) ^ 4 * (B.card : ℝ) ^ 2 * ((B.card : ℝ) * f 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (A.card : ℝ) ^ 4 * (B.card : ℝ) ^ 3 * f 8 := by ring
  have e4 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 16 ≤ (A.card : ℝ) ^ 8 * (B.card : ℝ) ^ 7 * f 16 := by
    calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 16
        = ((∑ x ∈ A, ∑ y ∈ B, P x y) ^ 8) ^ 2 := by ring
      _ ≤ ((A.card : ℝ) ^ 4 * (B.card : ℝ) ^ 3 * f 8) ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
      _ = (A.card : ℝ) ^ 8 * (B.card : ℝ) ^ 6 * (f 8) ^ 2 := by ring
      _ ≤ (A.card : ℝ) ^ 8 * (B.card : ℝ) ^ 6 * ((B.card : ℝ) * f 16) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (A.card : ℝ) ^ 8 * (B.card : ℝ) ^ 7 * f 16 := by ring
  have e5 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 32 ≤ (A.card : ℝ) ^ 16 * (B.card : ℝ) ^ 15 * f 32 := by
    calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 32
        = ((∑ x ∈ A, ∑ y ∈ B, P x y) ^ 16) ^ 2 := by ring
      _ ≤ ((A.card : ℝ) ^ 8 * (B.card : ℝ) ^ 7 * f 16) ^ 2 := pow_le_pow_left₀ (by positivity) e4 2
      _ = (A.card : ℝ) ^ 16 * (B.card : ℝ) ^ 14 * (f 16) ^ 2 := by ring
      _ ≤ (A.card : ℝ) ^ 16 * (B.card : ℝ) ^ 14 * ((B.card : ℝ) * f 32) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (A.card : ℝ) ^ 16 * (B.card : ℝ) ^ 15 * f 32 := by ring
  have e6 : (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 64 ≤ (A.card : ℝ) ^ 32 * (B.card : ℝ) ^ 31 * f 64 := by
    calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 64
        = ((∑ x ∈ A, ∑ y ∈ B, P x y) ^ 32) ^ 2 := by ring
      _ ≤ ((A.card : ℝ) ^ 16 * (B.card : ℝ) ^ 15 * f 32) ^ 2 := pow_le_pow_left₀ (by positivity) e5 2
      _ = (A.card : ℝ) ^ 32 * (B.card : ℝ) ^ 30 * (f 32) ^ 2 := by ring
      _ ≤ (A.card : ℝ) ^ 32 * (B.card : ℝ) ^ 30 * ((B.card : ℝ) * f 64) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (A.card : ℝ) ^ 32 * (B.card : ℝ) ^ 31 * f 64 := by ring
  calc (∑ x ∈ A, ∑ y ∈ B, P x y) ^ 128
      = ((∑ x ∈ A, ∑ y ∈ B, P x y) ^ 64) ^ 2 := by ring
    _ ≤ ((A.card : ℝ) ^ 32 * (B.card : ℝ) ^ 31 * f 64) ^ 2 := pow_le_pow_left₀ (by positivity) e6 2
    _ = (A.card : ℝ) ^ 64 * (B.card : ℝ) ^ 62 * (f 64) ^ 2 := by ring
    _ ≤ (A.card : ℝ) ^ 64 * (B.card : ℝ) ^ 62 * ((B.card : ℝ) * f 128) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (A.card : ℝ) ^ 64 * (B.card : ℝ) ^ 63 * f 128 := by ring
    _ ≤ (A.card : ℝ) ^ 64 * (B.card : ℝ) ^ 63 * ((B.card : ℝ) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left h128 (by positivity)

lemma bernoulli16 (t : ℕ) (ht : t ≤ 16) : ((16 - t : ℕ) : ℝ) / 16 ≤ (15 / 16 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have ht16 : t ≤ 16 := by omega
    have h1 := ih ht16
    have hpow_le : (15 / 16 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcast : ((16 - (t + 1) : ℕ) : ℝ) / 16 = ((16 - t : ℕ) : ℝ) / 16 - 1 / 16 := by
      have : (16 - t : ℕ) = (16 - (t + 1) : ℕ) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast, pow_succ]
    linarith

lemma walk_step_kernel (k : ℕ) :
    ∃ K : (Fin k → Bool) → (Fin k → Bool) → ℝ,
      (∀ x y, 0 ≤ K x y) ∧
      (∀ x y, K x y = K y x) ∧
      (∀ x, ∑ y, K x y = 1) ∧
      (∀ x y, 0 < K x y → ∀ b : ℕ,
        ((Finset.univ : Finset (Fin k)).filter (fun u => u.val / 16 = b ∧ x u ≠ y u)).card ≤ 1) ∧
      (∀ x y, matPow K 128 x y ≤ (257 / 256 : ℝ) ^ k / (2 : ℝ) ^ k) := by
  classical
  let B := (k + 15) / 16
  let hit (s : Fin B → Fin 16) (u : Fin k) : Prop :=
    ∃ h : u.val / 16 < B, (s ⟨u.val / 16, h⟩).val = u.val % 16
  let kerS (S : Finset (Fin k)) (x y : Fin k → Bool) : ℝ :=
    if ∀ u : Fin k, u ∉ S → x u = y u then (1 / 2 : ℝ) ^ S.card else 0
  have hkerS_mul : ∀ S1 S2 : Finset (Fin k), ∀ x y : Fin k → Bool,
      matMul (kerS S1) (kerS S2) x y = kerS (S1 ∪ S2) x y := by
    intro S1 S2 x y
    simp only [matMul, kerS]
    by_cases hxy : ∀ u : Fin k, u ∉ S1 ∪ S2 → x u = y u
    · rw [if_pos hxy]
      have hterm : ∀ z : Fin k → Bool,
          (if ∀ u, u ∉ S1 → x u = z u then (1 / 2 : ℝ) ^ S1.card else 0) *
          (if ∀ u, u ∉ S2 → z u = y u then (1 / 2 : ℝ) ^ S2.card else 0) =
          if (∀ u, u ∉ S1 → z u = x u) ∧ (∀ u, u ∉ S2 → z u = y u) then
            (1 / 2 : ℝ) ^ (S1.card + S2.card) else 0 := by
        intro z
        by_cases h1 : ∀ u, u ∉ S1 → x u = z u
        · by_cases h2 : ∀ u, u ∉ S2 → z u = y u
          · have h1' : ∀ u, u ∉ S1 → z u = x u := fun u hu => (h1 u hu).symm
            rw [if_pos h1, if_pos h2, if_pos ⟨h1', h2⟩, pow_add]
          · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
        · have h1' : ¬ ∀ u, u ∉ S1 → z u = x u := fun h => h1 fun u hu => (h u hu).symm
          rw [if_neg h1, zero_mul, if_neg (fun h => h1' h.1)]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      let goodZ := (Finset.univ : Finset (Fin k → Bool)).filter fun z =>
        (∀ u, u ∉ S1 → z u = x u) ∧ (∀ u, u ∉ S2 → z u = y u)
      have hcardZ : goodZ.card = 2 ^ (S1 ∩ S2).card := by
        let f : (Fin k → Bool) → ({ u : Fin k // u ∈ S1 ∩ S2 } → Bool) := fun z u => z u.1
        have hbij : goodZ.card = (Finset.univ : Finset ({ u : Fin k // u ∈ S1 ∩ S2 } → Bool)).card := by
          refine Finset.card_bij (fun z _ => f z) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro z1 h1 z2 h2 heq
            obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
            obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
            funext u
            by_cases hu1 : u ∈ S1
            · by_cases hu2 : u ∈ S2
              · exact congrFun heq ⟨u, Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩
              · rw [h1b u hu2, h2b u hu2]
            · rw [h1a u hu1, h2a u hu1]
          · intro g _
            let z : Fin k → Bool := fun u =>
              if hu : u ∈ S1 ∩ S2 then g ⟨u, hu⟩
              else if u ∉ S1 then x u else y u
            refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · intro u hu1
              have hu12 : u ∉ S1 ∩ S2 := fun h => hu1 (Finset.mem_inter.mp h).1
              simp [z, hu12, hu1]
            · intro u hu2
              have hu12 : u ∉ S1 ∩ S2 := fun h => hu2 (Finset.mem_inter.mp h).2
              by_cases hu1 : u ∈ S1
              · simp only [z, hu12, dite_false, hu1, not_true_eq_false, ite_false]
              · simp only [z, hu12, dite_false, hu1, not_false_eq_true, ite_true]
                exact hxy u (by simp [hu1, hu2])
            · funext ⟨u, hu⟩
              simp only [f, z, hu, dite_true]
        rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      change (goodZ.card : ℝ) * (1 / 2 : ℝ) ^ (S1.card + S2.card) = (1 / 2 : ℝ) ^ (S1 ∪ S2).card
      rw [hcardZ, Nat.cast_pow, Nat.cast_ofNat]
      have hcu : (S1 ∪ S2).card + (S1 ∩ S2).card = S1.card + S2.card := Finset.card_union_add_card_inter S1 S2
      rw [← hcu, pow_add]
      have hinv : (2 : ℝ) ^ (S1 ∩ S2).card * (1 / 2 : ℝ) ^ (S1 ∩ S2).card = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (S1 ∩ S2).card * ((1 / 2 : ℝ) ^ (S1 ∪ S2).card * (1 / 2 : ℝ) ^ (S1 ∩ S2).card)
          = (1 / 2 : ℝ) ^ (S1 ∪ S2).card * ((2 : ℝ) ^ (S1 ∩ S2).card * (1 / 2 : ℝ) ^ (S1 ∩ S2).card) := by ring
        _ = (1 / 2 : ℝ) ^ (S1 ∪ S2).card := by rw [hinv, mul_one]
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      push Not at hxy
      obtain ⟨u, hu, hne⟩ := hxy
      have hu1 : u ∉ S1 := fun h => hu (Finset.mem_union_left _ h)
      have hu2 : u ∉ S2 := fun h => hu (Finset.mem_union_right _ h)
      by_cases h1 : ∀ v, v ∉ S1 → x v = z v
      · have h2 : ¬ ∀ v, v ∉ S2 → z v = y v := fun h => hne ((h1 u hu1).trans (h u hu2))
        simp [h1, h2]
      · simp [h1]
  let K (x y : Fin k → Bool) : ℝ :=
    (1 / (16 : ℝ) ^ B) * ∑ s : Fin B → Fin 16, kerS (Finset.univ.filter (hit s)) x y
  have hKnn : ∀ x y, 0 ≤ K x y := fun x y => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
    simp only [kerS]; split_ifs <;> positivity
  have hKsymm : ∀ x y, K x y = K y x := fun x y => by
    simp only [K, kerS]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have hiff : (∀ u, u ∉ Finset.univ.filter (hit s) → x u = y u) ↔
        (∀ u, u ∉ Finset.univ.filter (hit s) → y u = x u) :=
      ⟨fun h u hu => (h u hu).symm, fun h u hu => (h u hu).symm⟩
    simp only [hiff]
  have hKrow : ∀ x, ∑ y, K x y = 1 := fun x => by
    simp only [K]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hS1 : ∀ S : Finset (Fin k), ∑ y : Fin k → Bool, kerS S x y = 1 := by
      intro S
      have := hkerS_mul S Finset.univ x x
      rw [Finset.union_eq_right.mpr (Finset.subset_univ S)] at this
      simp only [matMul, kerS, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
        implies_true, ite_true, Finset.card_univ, Fintype.card_fin] at this
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      rw [← Finset.sum_mul] at this
      exact (mul_eq_right₀ (ne_of_gt hpos)).mp this
    simp_rw [hS1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (16 : ℝ) ^ B ≠ 0 := by positivity
    field_simp
  have hKnear : ∀ x y, 0 < K x y → ∀ b : ℕ,
      ((Finset.univ : Finset (Fin k)).filter (fun u => u.val / 16 = b ∧ x u ≠ y u)).card ≤ 1 := by
    intro x y hpos b
    have hex : ∃ s : Fin B → Fin 16, 0 < kerS (Finset.univ.filter (hit s)) x y := by
      by_contra hall
      push Not at hall
      have hle : K x y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Finset.sum_nonpos fun s _ => hall s)
      linarith
    obtain ⟨s, hs⟩ := hex
    have hagree : ∀ u : Fin k, u ∉ Finset.univ.filter (hit s) → x u = y u := by
      by_contra h
      simp only [kerS, if_neg h] at hs
      linarith
    refine Finset.card_le_one.mpr fun u1 hu1 u2 hu2 => ?_
    obtain ⟨hb1, hne1⟩ := (Finset.mem_filter.mp hu1).2
    obtain ⟨hb2, hne2⟩ := (Finset.mem_filter.mp hu2).2
    have hh1 : hit s u1 := by
      by_contra hn; exact hne1 (hagree u1 (by simp [hn]))
    have hh2 : hit s u2 := by
      by_contra hn; exact hne2 (hagree u2 (by simp [hn]))
    obtain ⟨hlt1, hmod1⟩ := hh1
    obtain ⟨hlt2, hmod2⟩ := hh2
    have hdiv : u1.val / 16 = u2.val / 16 := hb1.trans hb2.symm
    have hmod : u1.val % 16 = u2.val % 16 := by
      rw [← hmod1, ← hmod2]
      congr 2
      exact Fin.ext hdiv
    exact Fin.ext (by omega)
  have hKpow : ∀ m : ℕ, ∀ x y : Fin k → Bool,
      matPow K m x y = (1 / (16 : ℝ) ^ (m * B)) *
        ∑ ss : Fin m → Fin B → Fin 16,
          kerS (Finset.univ.filter fun u => ∃ t : Fin m, hit (ss t) u) x y := by
    intro m
    induction m with
    | zero =>
      intro x y
      simp only [zero_mul, pow_zero, div_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
        IsEmpty.exists_iff, Finset.filter_false, kerS, Finset.notMem_empty, not_false_eq_true,
        forall_const, Finset.card_empty, pow_zero, matPow]
      by_cases h : x = y
      · subst h; simp
      · have hne : ¬ ∀ u, x u = y u := fun h' => h (funext h')
        simp [h, hne]
    | succ m ih =>
      intro x y
      show matMul (matPow K m) K x y = _
      simp only [matMul, ih, K]
      have hfactor : ∀ z : Fin k → Bool,
          ((1 / (16 : ℝ) ^ (m * B)) * ∑ ss : Fin m → Fin B → Fin 16,
            kerS (Finset.univ.filter fun u => ∃ t : Fin m, hit (ss t) u) x z) *
          ((1 / (16 : ℝ) ^ B) * ∑ s : Fin B → Fin 16, kerS (Finset.univ.filter (hit s)) z y) =
          (1 / (16 : ℝ) ^ ((m + 1) * B)) * ∑ ss : Fin m → Fin B → Fin 16, ∑ s : Fin B → Fin 16,
            kerS (Finset.univ.filter fun u => ∃ t : Fin m, hit (ss t) u) x z *
            kerS (Finset.univ.filter (hit s)) z y := by
        intro z
        rw [add_mul, one_mul, pow_add, ← one_div_mul_one_div, mul_mul_mul_comm, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun ss _ => Finset.mul_sum _ _ _
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      trans ∑ ss : Fin m → Fin B → Fin 16, ∑ s : Fin B → Fin 16,
          kerS ((Finset.univ.filter fun u => ∃ t : Fin m, hit (ss t) u) ∪ Finset.univ.filter (hit s)) x y
      · refine Finset.sum_congr rfl fun ss _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        exact hkerS_mul _ _ x y
      · rw [← Fintype.sum_prod_type']
        refine Finset.sum_bij (fun p _ => Fin.snoc p.1 p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · rintro ⟨ss1, s1⟩ _ ⟨ss2, s2⟩ _ heq
          refine Prod.ext (funext fun t => ?_) ?_
          · have := congrFun heq t.castSucc; simpa [Fin.snoc_castSucc] using this
          · have := congrFun heq (Fin.last m); simpa [Fin.snoc_last] using this
        · intro ss _
          refine ⟨(Fin.init ss, ss (Fin.last m)), Finset.mem_univ _, ?_⟩
          exact Fin.snoc_init_self ss
        · rintro ⟨ss, s⟩ _
          congr 1
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨t, ht⟩ | hs)
            · exact ⟨t.castSucc, by simpa [Fin.snoc_castSucc] using ht⟩
            · exact ⟨Fin.last m, by simpa [Fin.snoc_last] using hs⟩
          · rintro ⟨t, ht⟩
            refine Fin.lastCases ?_ ?_ t ht
            · intro h; right; simpa [Fin.snoc_last] using h
            · intro t' h; left; exact ⟨t', by simpa [Fin.snoc_castSucc] using h⟩
  have hK128 : ∀ x y : Fin k → Bool, matPow K 128 x y ≤ (257 / 256 : ℝ) ^ k / (2 : ℝ) ^ k := by
    intro x y
    rw [hKpow 128 x y]
    have hterm_le : ∀ ss : Fin 128 → Fin B → Fin 16,
        kerS (Finset.univ.filter fun u => ∃ t : Fin 128, hit (ss t) u) x y ≤
          (∑ T : Finset (Fin k), if ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u then (1 : ℝ) else 0) / (2 : ℝ) ^ k := by
      intro ss
      let touched := (Finset.univ : Finset (Fin k)).filter fun u => ∃ t : Fin 128, hit (ss t) u
      let untouched := (Finset.univ : Finset (Fin k)) \ touched
      have hcard_sum : touched.card + untouched.card = k := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ touched)
        simpa [untouched, add_comm] using this
      have hpow_eq : (1 / 2 : ℝ) ^ touched.card = (2 : ℝ) ^ untouched.card / (2 : ℝ) ^ k := by
        have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ touched.card * (2 : ℝ) ^ untouched.card := by
          rw [← pow_add, hcard_sum]
        rw [h2k, one_div, inv_pow]
        field_simp
      have h2u : (2 : ℝ) ^ untouched.card =
          ∑ T : Finset (Fin k), if ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u then (1 : ℝ) else 0 := by
        have hsub : (Finset.univ.filter fun T : Finset (Fin k) => ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u) =
            untouched.powerset := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, untouched, touched,
            Finset.subset_iff, Finset.mem_sdiff]
          exact ⟨fun h u hu ⟨t, ht⟩ => h u hu t ht, fun h u hu t ht => h hu ⟨t, ht⟩⟩
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
          hsub, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      simp only [kerS]
      split_ifs
      · rw [hpow_eq, h2u]
      · refine div_nonneg (Finset.sum_nonneg fun T _ => ?_) (by positivity)
        split_ifs <;> norm_num
    calc (1 / (16 : ℝ) ^ (128 * B)) * ∑ ss : Fin 128 → Fin B → Fin 16,
            kerS (Finset.univ.filter fun u => ∃ t : Fin 128, hit (ss t) u) x y
        ≤ (1 / (16 : ℝ) ^ (128 * B)) * ∑ ss : Fin 128 → Fin B → Fin 16,
            (∑ T : Finset (Fin k), if ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u then (1 : ℝ) else 0) / (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ss _ => hterm_le ss) (by positivity)
      _ = (∑ T : Finset (Fin k), (1 / (16 : ℝ) ^ (128 * B)) *
            ∑ ss : Fin 128 → Fin B → Fin 16, if ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u then (1 : ℝ) else 0) /
          (2 : ℝ) ^ k := by
          rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', Finset.mul_sum]
      _ ≤ (∑ T : Finset (Fin k), (1 / 256 : ℝ) ^ T.card) / (2 : ℝ) ^ k := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun T _ => ?_) (by positivity)
          let tb (b : Fin B) : Finset (Fin 16) :=
            Finset.univ.filter fun r : Fin 16 => ∃ u ∈ T, u.val / 16 = b.val ∧ u.val % 16 = r.val
          have htb_card : ∀ b : Fin B, (tb b).card = (T.filter fun u => u.val / 16 = b.val).card := by
            intro b
            symm
            refine Finset.card_bij (fun u _ => ⟨u.val % 16, Nat.mod_lt _ (by norm_num)⟩) ?_ ?_ ?_
            · intro u hu
              obtain ⟨huT, hdiv⟩ := Finset.mem_filter.mp hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huT, hdiv, rfl⟩
            · intro u1 h1 u2 h2 heq
              have hd1 := (Finset.mem_filter.mp h1).2
              have hd2 := (Finset.mem_filter.mp h2).2
              have hm := congrArg Fin.val heq
              dsimp only at hm
              exact Fin.ext (by omega)
            · intro r hr
              obtain ⟨u, huT, hdiv, hmod⟩ := (Finset.mem_filter.mp hr).2
              exact ⟨u, Finset.mem_filter.mpr ⟨huT, hdiv⟩, Fin.ext hmod⟩
          have hsum_tb : ∑ b : Fin B, (tb b).card = T.card := by
            simp_rw [htb_card]
            rw [← Finset.card_biUnion]
            · congr 1; ext u
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨⟨u.val / 16, by have := u.isLt; omega⟩, hu, rfl⟩⟩
            · intro b1 _ b2 _ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]
              intro u h1 h2
              exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          have hcnt : (∑ ss : Fin 128 → Fin B → Fin 16,
              if ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u then (1 : ℝ) else 0) =
              ∏ b : Fin B, ((16 - (tb b).card : ℕ) : ℝ) ^ 128 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            let goodSS := (Finset.univ : Finset (Fin 128 → Fin B → Fin 16)).filter fun ss =>
              ∀ u ∈ T, ∀ t : Fin 128, ¬ hit (ss t) u
            have hgood_eq : goodSS = Fintype.piFinset fun _ : Fin 128 =>
                Fintype.piFinset fun b : Fin B => Finset.univ \ tb b := by
              ext ss
              simp only [goodSS, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
                Finset.mem_sdiff, tb, hit, not_exists]
              constructor
              · rintro h t b u ⟨huT, hdiv, hmod⟩
                have hlt : u.val / 16 < B := by omega
                have hb_eq : (⟨u.val / 16, hlt⟩ : Fin B) = b := Fin.ext hdiv
                exact h u huT t hlt (by rw [hb_eq]; exact hmod.symm)
              · intro h u huT t hlt hmod
                exact h t ⟨u.val / 16, hlt⟩ u ⟨huT, rfl, hmod.symm⟩
            change (goodSS.card : ℝ) = _
            rw [hgood_eq, Fintype.card_piFinset]
            simp_rw [Fintype.card_piFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_prod,
              Finset.prod_pow]
          rw [hcnt]
          have h16B : (16 : ℝ) ^ (128 * B) = ∏ _b : Fin B, (16 : ℝ) ^ 128 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
          rw [h16B, one_div_mul_eq_div, ← Finset.prod_div_distrib]
          calc ∏ b : Fin B, ((16 - (tb b).card : ℕ) : ℝ) ^ 128 / (16 : ℝ) ^ 128
              = ∏ b : Fin B, (((16 - (tb b).card : ℕ) : ℝ) / 16) ^ 128 :=
                Finset.prod_congr rfl fun b _ => (div_pow _ _ 128).symm
            _ ≤ ∏ b : Fin B, (1 / 256 : ℝ) ^ (tb b).card := by
                have hprod_le : ∀ (s : Finset (Fin B)),
                    ∏ b ∈ s, (((16 - (tb b).card : ℕ) : ℝ) / 16) ^ 128 ≤
                    ∏ b ∈ s, (1 / 256 : ℝ) ^ (tb b).card := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert b s hbs ih =>
                    rw [Finset.prod_insert hbs, Finset.prod_insert hbs]
                    refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
                    have hle16 : (tb b).card ≤ 16 := by
                      have := Finset.card_le_univ (tb b); simpa using this
                    have hb1 := bernoulli16 (tb b).card hle16
                    have hb2 : ((15 / 16 : ℝ) ^ 128) ≤ 1 / 256 := by norm_num
                    calc (((16 - (tb b).card : ℕ) : ℝ) / 16) ^ 128
                        ≤ ((15 / 16 : ℝ) ^ (tb b).card) ^ 128 := pow_le_pow_left₀ (by positivity) hb1 128
                      _ = ((15 / 16 : ℝ) ^ 128) ^ (tb b).card := by rw [← pow_mul, mul_comm, pow_mul]
                      _ ≤ (1 / 256 : ℝ) ^ (tb b).card := pow_le_pow_left₀ (by positivity) hb2 _
                exact hprod_le Finset.univ
            _ = (1 / 256 : ℝ) ^ (∑ b : Fin B, (tb b).card) := Finset.prod_pow_eq_pow_sum _ _ _
            _ = (1 / 256 : ℝ) ^ T.card := by rw [hsum_tb]
      _ = (257 / 256 : ℝ) ^ k / (2 : ℝ) ^ k := by
          congr 1
          have hsum_pow : ∑ T : Finset (Fin k), (1 / 256 : ℝ) ^ T.card = (1 + 1 / 256 : ℝ) ^ k := by
            have := Fintype.sum_pow_mul_eq_add_pow (Fin k) (1 / 256 : ℝ) 1
            simpa [add_comm] using this
          rw [hsum_pow]; norm_num
  exact ⟨K, hKnn, hKsymm, hKrow, hKnear, hK128⟩

end PEqualNP.Outside.L_lib_1727

theorem PEqualNP.Outside.L_lib_1727 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat) (G : (Fin k → Bool) → (Fin k → Bool) → Prop),
  let pairs : Finset ((Fin k → Bool) × (Fin k → Bool)) := Finset.univ
  let E := (pairs.filter (fun xy => G xy.1 xy.2)).card
  let near := fun x y : Fin k → Bool => ∀ b : Nat,
    ((Finset.univ : Finset (Fin k)).filter
      (fun u => u.val / 16 = b ∧ x u ≠ y u)).card ≤ 1
  E^4 ≤ 2^(7*k) → ∀ (h : Nat) (L R : Fin h → (Fin k → Bool) → Nat),
    (∀ i x y, L i x = R i y → G x y) →
    (∀ x y, near x y → ∃ i, L i x = R i y) →
    2^(7*k) ≤ h^8192 := by
  classical
  intro k G
  dsimp only
  intro hE h L R hsound hcover
  obtain ⟨K, hKnn, hKsymm, hKrow, hKnear, hK128⟩ := PEqualNP.Outside.L_lib_1727.walk_step_kernel k
  let W := Fin k → Bool
  let N : ℝ := (2 : ℝ) ^ k
  have hNpos : 0 < N := by positivity
  have hF64 : ((257 / 256 : ℝ) ^ k) ^ 64 ≤ N := by
    rw [← pow_mul, mul_comm k 64, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (257 / 256 : ℝ) ^ 64 ≤ 2) k
  let r : ℝ := ((2 : ℝ) ^ (7 * k)) ^ (-(1 / 8192 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr8192 : r ^ 8192 = ((2 : ℝ) ^ (7 * k))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one]
  have hrect : ∀ (i : Fin h) (v : ℕ),
      let A := (Finset.univ : Finset W).filter fun x => L i x = v
      let B := (Finset.univ : Finset W).filter fun y => R i y = v
      (∑ x ∈ A, ∑ y ∈ B, K x y) / N ≤ Real.sqrt ((A.card : ℝ) / N * ((B.card : ℝ) / N)) * r := by
    intro i v A B
    let a : ℝ := (A.card : ℝ) / N
    let b : ℝ := (B.card : ℝ) / N
    let m : ℝ := (∑ x ∈ A, ∑ y ∈ B, K x y) / N
    have hm_nn : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hKnn x y) (le_of_lt hNpos)
    have ha_nn : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
    have hb_nn : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
    have hAB_le_E : A.card * B.card ≤ ((Finset.univ : Finset (W × W)).filter fun xy => G xy.1 xy.2).card := by
      have hsub : A ×ˢ B ⊆ (Finset.univ : Finset (W × W)).filter fun xy => G xy.1 xy.2 := by
        intro xy hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsound i xy.1 xy.2
          ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)⟩
      simpa only [Finset.card_product] using Finset.card_le_card hsub
    have hab4 : (a * b) ^ 4 ≤ N⁻¹ := by
      have hE' : ((Finset.univ : Finset (W × W)).filter fun xy => G xy.1 xy.2).card ^ 4 ≤ 2 ^ (7 * k) := by
        convert hE
      have h1 : ((A.card : ℝ) * (B.card : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (7 * k) := by
        have hnat : (A.card * B.card) ^ 4 ≤ 2 ^ (7 * k) :=
          le_trans (Nat.pow_le_pow_left hAB_le_E 4) hE'
        exact_mod_cast hnat
      have hN8 : N ^ 8 = (2 : ℝ) ^ (7 * k) * N := by
        dsimp only [N]; rw [← pow_mul 2 k 8, ← pow_add 2 (7 * k) k, show k * 8 = 7 * k + k by omega]
      have : (a * b) ^ 4 = ((A.card : ℝ) * (B.card : ℝ)) ^ 4 / N ^ 8 := by
        simp only [a, b]; field_simp
      rw [this, hN8, div_le_iff₀ (by positivity)]
      calc ((A.card : ℝ) * (B.card : ℝ)) ^ 4
          ≤ (2 : ℝ) ^ (7 * k) := h1
        _ = N⁻¹ * ((2 : ℝ) ^ (7 * k) * N) := by field_simp
    have hbound1 : m ^ 128 ≤ (a * b) ^ 64 * ((257 / 256 : ℝ) ^ k * b) := by
      have h1 := PEqualNP.Outside.L_lib_1727.mass_pow128_bound K hKnn hKsymm A B ((257 / 256 : ℝ) ^ k / N) hK128
      have hm128 : m ^ 128 = (∑ x ∈ A, ∑ y ∈ B, K x y) ^ 128 / N ^ 128 := div_pow _ _ 128
      rw [hm128, div_le_iff₀ (by positivity)]
      calc (∑ x ∈ A, ∑ y ∈ B, K x y) ^ 128
          ≤ (A.card : ℝ) ^ 64 * (B.card : ℝ) ^ 63 * ((B.card : ℝ) ^ 2 * ((257 / 256 : ℝ) ^ k / N)) := h1
        _ = (a * b) ^ 64 * ((257 / 256 : ℝ) ^ k * b) * N ^ 128 := by
            simp only [a, b]; field_simp
    have hbound2 : m ^ 128 ≤ (a * b) ^ 64 * ((257 / 256 : ℝ) ^ k * a) := by
      have h1 := PEqualNP.Outside.L_lib_1727.mass_pow128_bound K hKnn hKsymm B A ((257 / 256 : ℝ) ^ k / N) hK128
      have hsym : ∑ x ∈ B, ∑ y ∈ A, K x y = ∑ x ∈ A, ∑ y ∈ B, K x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hKsymm y x
      rw [hsym] at h1
      have hm128 : m ^ 128 = (∑ x ∈ A, ∑ y ∈ B, K x y) ^ 128 / N ^ 128 := div_pow _ _ 128
      rw [hm128, div_le_iff₀ (by positivity)]
      calc (∑ x ∈ A, ∑ y ∈ B, K x y) ^ 128
          ≤ (B.card : ℝ) ^ 64 * (A.card : ℝ) ^ 63 * ((A.card : ℝ) ^ 2 * ((257 / 256 : ℝ) ^ k / N)) := h1
        _ = (a * b) ^ 64 * ((257 / 256 : ℝ) ^ k * a) * N ^ 128 := by
            simp only [a, b]; field_simp
    have hbound256 : m ^ 256 ≤ (a * b) ^ 128 * ((257 / 256 : ℝ) ^ k) ^ 2 * (a * b) := by
      calc m ^ 256
          = m ^ 128 * m ^ 128 := by ring
        _ ≤ ((a * b) ^ 64 * ((257 / 256 : ℝ) ^ k * b)) * ((a * b) ^ 64 * ((257 / 256 : ℝ) ^ k * a)) :=
            mul_le_mul hbound1 hbound2 (by positivity) (by positivity)
        _ = (a * b) ^ 128 * ((257 / 256 : ℝ) ^ k) ^ 2 * (a * b) := by ring
    have hbound8192 : m ^ 8192 ≤ (Real.sqrt (a * b) * r) ^ 8192 := by
      have hsqrt_pow : (Real.sqrt (a * b) * r) ^ 8192 = (a * b) ^ 4096 * ((2 : ℝ) ^ (7 * k))⁻¹ := by
        rw [mul_pow, hr8192, show (8192 : ℕ) = 2 * 4096 by rfl, pow_mul, Real.sq_sqrt (mul_nonneg ha_nn hb_nn)]
      rw [hsqrt_pow]
      have hN7 : ((257 / 256 : ℝ) ^ k) ^ 64 * (a * b) ^ 32 ≤ ((2 : ℝ) ^ (7 * k))⁻¹ := by
        have hab32 : (a * b) ^ 32 ≤ (N⁻¹) ^ 8 := by
          rw [show (32 : ℕ) = 4 * 8 by rfl, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hab4 8
        calc ((257 / 256 : ℝ) ^ k) ^ 64 * (a * b) ^ 32
            ≤ N * (N⁻¹) ^ 8 := mul_le_mul hF64 hab32 (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ (7 * k))⁻¹ := by
              simp only [N, inv_pow, ← pow_mul]
              rw [show k * 8 = 7 * k + k by omega, pow_add]
              field_simp
      calc m ^ 8192
          = (m ^ 256) ^ 32 := by ring
        _ ≤ ((a * b) ^ 128 * ((257 / 256 : ℝ) ^ k) ^ 2 * (a * b)) ^ 32 :=
            pow_le_pow_left₀ (by positivity) hbound256 32
        _ = (a * b) ^ 4096 * (((257 / 256 : ℝ) ^ k) ^ 64 * (a * b) ^ 32) := by ring
        _ ≤ (a * b) ^ 4096 * ((2 : ℝ) ^ (7 * k))⁻¹ :=
            mul_le_mul_of_nonneg_left hN7 (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num : 8192 ≠ 0) (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hrpos)) hbound8192
  have h1_le : (1 : ℝ) ≤ (h : ℝ) * r := by
    have htotal : (1 : ℝ) = (∑ x : W, ∑ y : W, K x y) / N := by
      have hKrow' : ∀ x : W, ∑ y : W, K x y = 1 := hKrow
      simp_rw [hKrow']
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      exact (div_self (ne_of_gt hNpos)).symm
    have hcov_sum : ∑ x : W, ∑ y : W, K x y ≤
        ∑ i : Fin h, ∑ v ∈ (Finset.univ.image (L i)),
          ∑ x ∈ (Finset.univ.filter fun x => L i x = v),
            ∑ y ∈ (Finset.univ.filter fun y => R i y = v), K x y := by
      have hinner : ∀ i : Fin h,
          ∑ v ∈ (Finset.univ.image (L i)),
            ∑ x ∈ (Finset.univ.filter fun x => L i x = v),
              ∑ y ∈ (Finset.univ.filter fun y => R i y = v), K x y =
          ∑ x : W, ∑ y : W, if L i x = R i y then K x y else 0 := by
        intro i
        have hpart : ∀ x : W, ∑ y ∈ (Finset.univ.filter fun y => R i y = L i x), K x y =
            ∑ y : W, if L i x = R i y then K x y else 0 := by
          intro x
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by simp [eq_comm]
        have hrew : ∑ v ∈ Finset.univ.image (L i),
            ∑ x ∈ Finset.univ.filter (fun x => L i x = v),
              ∑ y ∈ Finset.univ.filter (fun y => R i y = v), K x y =
            ∑ v ∈ Finset.univ.image (L i),
            ∑ x ∈ Finset.univ.filter (fun x => L i x = v),
              ∑ y ∈ Finset.univ.filter (fun y => R i y = L i x), K x y :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => by
            rw [(Finset.mem_filter.mp hx).2]
        rw [hrew, ← Finset.sum_biUnion]
        · have huniv : (Finset.univ.image (L i)).biUnion (fun v => Finset.univ.filter fun x => L i x = v) = Finset.univ := by
            ext x; simp
          rw [huniv]
          exact Finset.sum_congr rfl fun x _ => hpart x
        · intro v1 _ v2 _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simp_rw [hinner]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hpos : 0 < K x y
      · obtain ⟨i0, hi0⟩ := hcover x y (by convert hKnear x y hpos)
        calc K x y
            = if L i0 x = R i0 y then K x y else 0 := by simp [hi0]
          _ ≤ ∑ i : Fin h, if L i x = R i y then K x y else 0 :=
              Finset.single_le_sum (f := fun i : Fin h => if L i x = R i y then K x y else 0)
                (fun i _ => by split_ifs; exact hKnn x y; norm_num) (Finset.mem_univ i0)
      · have h0 : K x y = 0 := le_antisymm (le_of_not_gt hpos) (hKnn x y)
        rw [h0]
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    have hlayer : ∀ i : Fin h,
        (∑ v ∈ Finset.univ.image (L i),
          ∑ x ∈ (Finset.univ.filter fun x => L i x = v),
            ∑ y ∈ (Finset.univ.filter fun y => R i y = v), K x y) / N ≤ r := by
      intro i
      rw [Finset.sum_div]
      calc ∑ v ∈ Finset.univ.image (L i),
              (∑ x ∈ (Finset.univ.filter fun x => L i x = v),
                ∑ y ∈ (Finset.univ.filter fun y => R i y = v), K x y) / N
          ≤ ∑ v ∈ Finset.univ.image (L i),
              Real.sqrt (((Finset.univ.filter fun x => L i x = v).card : ℝ) / N *
                (((Finset.univ.filter fun y => R i y = v).card : ℝ) / N)) * r :=
            Finset.sum_le_sum fun v _ => hrect i v
        _ = (∑ v ∈ Finset.univ.image (L i),
              Real.sqrt (((Finset.univ.filter fun x => L i x = v).card : ℝ) / N) *
              Real.sqrt (((Finset.univ.filter fun y => R i y = v).card : ℝ) / N)) * r := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => by
              rw [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos))]
        _ ≤ 1 * r := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hrpos)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.image (L i))
              (fun v => Real.sqrt (((Finset.univ.filter fun x => L i x = v).card : ℝ) / N))
              (fun v => Real.sqrt (((Finset.univ.filter fun y => R i y = v).card : ℝ) / N))
            have hsumL : ∑ v ∈ Finset.univ.image (L i),
                (Real.sqrt (((Finset.univ.filter fun x => L i x = v).card : ℝ) / N)) ^ 2 = 1 := by
              simp_rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos))]
              rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion]
              · have huniv : (Finset.univ.image (L i)).biUnion (fun v => Finset.univ.filter fun x => L i x = v) = Finset.univ := by
                  ext x; simp
                rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                  Nat.cast_pow, Nat.cast_ofNat]
                exact div_self (ne_of_gt hNpos)
              · intro v1 _ v2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
                intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hsumR : ∑ v ∈ Finset.univ.image (L i),
                (Real.sqrt (((Finset.univ.filter fun y => R i y = v).card : ℝ) / N)) ^ 2 ≤ 1 := by
              simp_rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos))]
              rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion]
              · rw [div_le_one hNpos]
                have hle : ((Finset.univ.image (L i)).biUnion (fun v => Finset.univ.filter fun y => R i y = v)).card ≤ 2 ^ k := by
                  calc _ ≤ (Finset.univ : Finset W).card := Finset.card_le_univ _
                    _ = 2 ^ k := by simp [W]
                dsimp only [N]
                exact_mod_cast hle
              · intro v1 _ v2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
                intro y h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hsumL, one_mul] at hcs
            have hsq1 : (∑ v ∈ Finset.univ.image (L i),
                Real.sqrt (((Finset.univ.filter fun x => L i x = v).card : ℝ) / N) *
                Real.sqrt (((Finset.univ.filter fun y => R i y = v).card : ℝ) / N)) ^ 2 ≤ 1 ^ 2 := by
              simpa using le_trans hcs hsumR
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq1
        _ = r := one_mul r
    calc (1 : ℝ)
        = (∑ x : W, ∑ y : W, K x y) / N := htotal
      _ ≤ (∑ i : Fin h, ∑ v ∈ Finset.univ.image (L i),
            ∑ x ∈ (Finset.univ.filter fun x => L i x = v),
              ∑ y ∈ (Finset.univ.filter fun y => R i y = v), K x y) / N :=
          div_le_div_of_nonneg_right hcov_sum (le_of_lt hNpos)
      _ = ∑ i : Fin h, (∑ v ∈ Finset.univ.image (L i),
            ∑ x ∈ (Finset.univ.filter fun x => L i x = v),
              ∑ y ∈ (Finset.univ.filter fun y => R i y = v), K x y) / N := Finset.sum_div _ _ _
      _ ≤ ∑ _i : Fin h, r := Finset.sum_le_sum fun i _ => hlayer i
      _ = (h : ℝ) * r := by simp
  have hreal : (2 : ℝ) ^ (7 * k) ≤ (h : ℝ) ^ 8192 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1_le 8192
    rw [one_pow, mul_pow, hr8192] at hpow
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (7 * k) := by positivity
    calc (2 : ℝ) ^ (7 * k)
        = (2 : ℝ) ^ (7 * k) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (7 * k) * ((h : ℝ) ^ 8192 * ((2 : ℝ) ^ (7 * k))⁻¹) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hpos)
      _ = (h : ℝ) ^ 8192 := by field_simp
  exact_mod_cast hreal
