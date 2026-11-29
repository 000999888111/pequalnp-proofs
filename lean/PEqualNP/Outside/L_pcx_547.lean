import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_547_aux

open Finset

section Chernoff

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Number of hits of a draw sequence in `A`. -/
def hits (A : Finset R) {M : ℕ} (f : Fin M → R) : ℕ := (univ.filter (fun s => f s ∈ A)).card

omit [Fintype R] in
lemma pow_hits (A : Finset R) {M : ℕ} (f : Fin M → R) (x : ℝ) :
    x ^ hits A f = ∏ s, (if f s ∈ A then x else 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

lemma sum_pow_hits (A : Finset R) (M : ℕ) (x : ℝ) :
    ∑ f : Fin M → R, x ^ hits A f = ((Fintype.card R : ℝ) + (x - 1) * A.card) ^ M := by
  simp_rw [pow_hits]
  have h := Finset.prod_univ_sum (fun _ : Fin M => (univ : Finset R))
    (fun _ r => if r ∈ A then x else (1 : ℝ))
  rw [Fintype.piFinset_univ] at h
  rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : ∀ r : R, (if r ∈ A then x else 1) = 1 + (if r ∈ A then x - 1 else 0) := by
    intro r; split_ifs <;> ring
  simp_rw [h2, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ]
  simp only [nsmul_eq_mul, mul_one]
  ring

lemma one_add_pow_le (ρ α y : ℝ) (M : ℕ) (hρ : 0 < ρ) (hα : 0 ≤ α) (hαρ : α ≤ ρ)
    (hy : -1 ≤ y) :
    (ρ + y * α) ^ M ≤ ρ ^ M * Real.exp (y * (M * α / ρ)) := by
  have h1 : ρ + y * α = ρ * (1 + y * α / ρ) := by field_simp
  have h2 : 0 ≤ 1 + y * α / ρ := by
    have : -1 ≤ y * α / ρ := by
      rw [le_div_iff₀ hρ]; nlinarith
    linarith
  rw [h1, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ.le M)
  calc (1 + y * α / ρ) ^ M ≤ (Real.exp (y * α / ρ)) ^ M := by
        apply pow_le_pow_left₀ h2; linarith [Real.add_one_le_exp (y * α / ρ)]
    _ = Real.exp (y * (M * α / ρ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

lemma upper_tail (A : Finset R) (M : ℕ) (l u : ℝ) (hl : 0 ≤ l) :
    ((univ.filter (fun f : Fin M → R => u < (hits A f : ℝ))).card : ℝ) * Real.exp (l * u)
      ≤ ((Fintype.card R : ℝ) + (Real.exp l - 1) * A.card) ^ M := by
  rw [← sum_pow_hits]
  calc ((univ.filter (fun f : Fin M → R => u < (hits A f : ℝ))).card : ℝ) * Real.exp (l * u)
        = ∑ f ∈ univ.filter (fun f : Fin M → R => u < (hits A f : ℝ)), Real.exp (l * u) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ univ.filter (fun f : Fin M → R => u < (hits A f : ℝ)), Real.exp l ^ hits A f := by
        apply sum_le_sum; intro f hf; rw [mem_filter] at hf
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; nlinarith [hf.2]
    _ ≤ ∑ f, Real.exp l ^ hits A f :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

lemma lower_tail (A : Finset R) (M : ℕ) (l u : ℝ) (hl : l ≤ 0) :
    ((univ.filter (fun f : Fin M → R => (hits A f : ℝ) < u)).card : ℝ) * Real.exp (l * u)
      ≤ ((Fintype.card R : ℝ) + (Real.exp l - 1) * A.card) ^ M := by
  rw [← sum_pow_hits]
  calc ((univ.filter (fun f : Fin M → R => (hits A f : ℝ) < u)).card : ℝ) * Real.exp (l * u)
        = ∑ f ∈ univ.filter (fun f : Fin M → R => (hits A f : ℝ) < u), Real.exp (l * u) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ univ.filter (fun f : Fin M → R => (hits A f : ℝ) < u), Real.exp l ^ hits A f := by
        apply sum_le_sum; intro f hf; rw [mem_filter] at hf
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; nlinarith [hf.2]
    _ ≤ ∑ f, Real.exp l ^ hits A f :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- Counting form of the two sided Chernoff bound with exponent `δ²μ/4`. -/
lemma chernoff (A : Finset R) (M : ℕ) (hR : 0 < Fintype.card R) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    ((univ.filter (fun f : Fin M → R =>
        (hits A f : ℝ) < (1 - δ) * (M * A.card / Fintype.card R) ∨
        (1 + δ) * (M * A.card / Fintype.card R) < hits A f)).card : ℝ)
      ≤ 2 * Real.exp (-(δ ^ 2 * (M * A.card / Fintype.card R) / 4)) *
          (Fintype.card R : ℝ) ^ M := by
  have hρ : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
  have hα : (0 : ℝ) ≤ A.card := by positivity
  have hαρ : (A.card : ℝ) ≤ Fintype.card R := by exact_mod_cast card_le_univ A
  have hμ : (0 : ℝ) ≤ M * A.card / Fintype.card R := by positivity
  set μ : ℝ := M * A.card / Fintype.card R with hμdef
  rw [filter_or]
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  push_cast
  have hlow : ((univ.filter (fun f : Fin M → R => (hits A f : ℝ) < (1 - δ) * μ)).card : ℝ)
      ≤ Real.exp (-(δ ^ 2 * μ / 4)) * (Fintype.card R : ℝ) ^ M := by
    have h1 := lower_tail A M (-(δ / 2)) ((1 - δ) * μ) (by linarith)
    have h2 := one_add_pow_le (Fintype.card R : ℝ) (A.card : ℝ) (Real.exp (-(δ / 2)) - 1) M hρ hα
      hαρ (by linarith [Real.exp_pos (-(δ / 2))])
    have h3 : Real.exp (-(δ / 2)) - 1 ≤ -(δ / 2) + (δ / 2) ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -(δ / 2))
        (by rw [abs_le]; constructor <;> linarith)
      have := (abs_le.mp this).2
      nlinarith
    have key : ((univ.filter (fun f : Fin M → R => (hits A f : ℝ) < (1 - δ) * μ)).card : ℝ) *
        Real.exp (-(δ / 2) * ((1 - δ) * μ)) ≤
        Real.exp (-(δ ^ 2 * μ / 4)) * (Fintype.card R : ℝ) ^ M *
          Real.exp (-(δ / 2) * ((1 - δ) * μ)) := by
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ (Fintype.card R : ℝ) ^ M * Real.exp ((-(δ / 2) + (δ / 2) ^ 2) * μ) := by
            gcongr
        _ = _ := by
            rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]; congr 2; ring
    exact le_of_mul_le_mul_right key (Real.exp_pos _)
  have hup : ((univ.filter (fun f : Fin M → R => (1 + δ) * μ < (hits A f : ℝ))).card : ℝ)
      ≤ Real.exp (-(δ ^ 2 * μ / 4)) * (Fintype.card R : ℝ) ^ M := by
    have h1 := upper_tail A M (δ / 2) ((1 + δ) * μ) (by linarith)
    have h2 := one_add_pow_le (Fintype.card R : ℝ) (A.card : ℝ) (Real.exp (δ / 2) - 1) M hρ hα
      hαρ (by linarith [Real.exp_pos (δ / 2)])
    have h3 : Real.exp (δ / 2) - 1 ≤ δ / 2 + (δ / 2) ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := δ / 2)
        (by rw [abs_le]; constructor <;> linarith)
      have := (abs_le.mp this).2
      nlinarith
    have key : ((univ.filter (fun f : Fin M → R => (1 + δ) * μ < (hits A f : ℝ))).card : ℝ) *
        Real.exp (δ / 2 * ((1 + δ) * μ)) ≤
        Real.exp (-(δ ^ 2 * μ / 4)) * (Fintype.card R : ℝ) ^ M *
          Real.exp (δ / 2 * ((1 + δ) * μ)) := by
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ (Fintype.card R : ℝ) ^ M * Real.exp ((δ / 2 + (δ / 2) ^ 2) * μ) := by
            gcongr
        _ = _ := by
            rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]; congr 2; ring
    exact le_of_mul_le_mul_right key (Real.exp_pos _)
  linarith

end Chernoff

section PermCount

lemma card_perm_map_iff {h : ℕ} (P Q : Finset (Fin h)) (hPQ : P.card = Q.card) :
    (univ.filter (fun π : Equiv.Perm (Fin h) => ∀ j, j ∈ P ↔ π j ∈ Q)).card
      = P.card.factorial * (h - P.card).factorial := by
  classical
  have e1 : {x // x ∈ P} ≃ {x // x ∈ Q} := Fintype.equivOfCardEq (by simp [hPQ])
  have e2 : {x // ¬ x ∈ P} ≃ {x // ¬ x ∈ Q} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [hPQ])
  set τ : Equiv.Perm (Fin h) := Equiv.subtypeCongr e1 e2 with hτdef
  have hτ : ∀ j, j ∈ P ↔ τ j ∈ Q := by
    intro j
    by_cases hj : j ∈ P
    · have : τ j = e1 ⟨j, hj⟩ := by
        simp [hτdef, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hj]
      rw [this]; simp [hj, (e1 ⟨j, hj⟩).2]
    · have : τ j = e2 ⟨j, hj⟩ := by
        simp [hτdef, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hj]
      rw [this]; simp [hj, (e2 ⟨j, hj⟩).2]
  have hτ' : ∀ y, τ⁻¹ y ∈ P ↔ y ∈ Q := by
    intro y; rw [hτ]; simp
  have hcard : (univ.filter (fun π : Equiv.Perm (Fin h) => ∀ j, j ∈ P ↔ π j ∈ Q)).card =
      Fintype.card {g : Equiv.Perm (Fin h) // (fun j : Fin h => decide (j ∈ P)) ∘ g =
        (fun j : Fin h => decide (j ∈ P))} := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv (Equiv.mulLeft τ⁻¹) ?_
    intro π
    constructor
    · intro H; funext j
      show decide (τ⁻¹ (π j) ∈ P) = decide (j ∈ P)
      apply decide_eq_decide.mpr
      rw [hτ', H]
    · intro H j
      have := congrFun H j
      have h2 : (τ⁻¹ (π j) ∈ P ↔ j ∈ P) := decide_eq_decide.mp this
      rw [hτ'] at h2
      exact h2.symm
  rw [hcard, DomMulAct.stabilizer_card, Fintype.prod_bool]
  have ht : Fintype.card {a : Fin h // decide (a ∈ P) = true} = P.card := by
    rw [Fintype.card_subtype]; congr 1; ext a; simp
  have hf : Fintype.card {a : Fin h // decide (a ∈ P) = false} = h - P.card := by
    rw [Fintype.card_subtype]
    have : univ.filter (fun a : Fin h => decide (a ∈ P) = false) = Pᶜ := by ext a; simp
    rw [this, card_compl, Fintype.card_fin]
  rw [ht, hf]

end PermCount

section Numeric

lemma exp_three_halves_gt_four : (4 : ℝ) < Real.exp (3 / 2) := by
  have h1 := Real.exp_one_gt_d9
  have h2 : (1 : ℝ) + 1 / 2 ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h3 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]; nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]

lemma union_numeric (T : ℕ) (x : ℝ) (hx : (3 / 2 : ℝ) * (T + 1) ≤ x) :
    (4 : ℝ) ^ T * (2 * Real.exp (-x)) < 1 := by
  have hq : 4 * Real.exp (-(3 / 2)) < 1 := by
    rw [Real.exp_neg]
    have := exp_three_halves_gt_four
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]; linarith
  have hpos : 0 ≤ 4 * Real.exp (-(3 / 2)) := by positivity
  have hpow : (4 * Real.exp (-(3 / 2))) ^ (T + 1) ≤ 1 := pow_le_one₀ hpos hq.le
  have he : Real.exp (-x) ≤ Real.exp (-(3 / 2)) ^ (T + 1) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have : (4 : ℝ) ^ T * (2 * Real.exp (-x)) ≤ (4 * Real.exp (-(3 / 2))) ^ (T + 1) / 2 := by
    calc (4 : ℝ) ^ T * (2 * Real.exp (-x)) ≤ 4 ^ T * (2 * Real.exp (-(3 / 2)) ^ (T + 1)) := by
          gcongr
      _ = (4 * Real.exp (-(3 / 2))) ^ (T + 1) / 2 := by rw [mul_pow, pow_succ]; ring
  linarith

end Numeric

section TypeCount

variable {n q h : ℕ}

/-- Number of top rows that a permutation keeps among the top columns. -/
def stay (q : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => i.val < q ∧ (σ i).val < q)).card

lemma stay_le (σ : Equiv.Perm (Fin n)) (hqn : q ≤ n) : stay q σ ≤ q := by
  unfold stay
  calc (univ.filter (fun i : Fin n => i.val < q ∧ (σ i).val < q)).card
      ≤ (univ.filter (fun i : Fin n => i.val < q)).card := by
        apply card_le_card; intro i; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1
    _ = q := by rw [Fin.card_filter_val_lt]; omega

lemma stay_complement (hqh : q + h = n) (σ : Equiv.Perm (Fin n)) :
    (univ.filter (fun i : Fin n => ¬ i.val < q ∧ ¬ (σ i).val < q)).card + q
      = h + stay q σ := by
  unfold stay
  have h1 : (univ.filter (fun i : Fin n => i.val < q)).card = q := by
    rw [Fin.card_filter_val_lt]; omega
  have h2' : (univ.filter (fun i : Fin n => (σ i).val < q)).card =
      (univ.filter (fun i : Fin n => i.val < q)).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha
    · intro a _ b _ hab; exact σ.injective hab
    · intro b hb
      refine ⟨σ.symm b, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢; simpa using hb
  have h2 : (univ.filter (fun i : Fin n => (σ i).val < q)).card = q := h2'.trans h1
  have h3 := Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun i : Fin n => i.val < q)) (fun i : Fin n => (σ i).val < q)
  have h4 := Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun i : Fin n => (σ i).val < q)) (fun i : Fin n => i.val < q)
  have h5 := Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun i : Fin n => ¬ i.val < q)) (fun i : Fin n => (σ i).val < q)
  have h6 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i : Fin n => i.val < q)
  simp only [filter_filter, card_univ, Fintype.card_fin] at h3 h4 h5 h6
  have e1 : univ.filter (fun i : Fin n => (σ i).val < q ∧ i.val < q) =
      univ.filter (fun i : Fin n => i.val < q ∧ (σ i).val < q) := by
    ext i; simp [and_comm]
  have e2 : univ.filter (fun i : Fin n => (σ i).val < q ∧ ¬ i.val < q) =
      univ.filter (fun i : Fin n => ¬ i.val < q ∧ (σ i).val < q) := by
    ext i; simp [and_comm]
  rw [e1, e2] at h4
  omega

/-- Bottom row number `j` (rows `q, …, q+h-1`). -/
def botRow (hqh : q + h = n) (j : Fin h) : Fin n := ⟨q + j.val, by omega⟩

/-- Top row number `j`, read inside `Fin h` (meaningful for `j < q`). -/
def topRow (hqh : q + h = n) (j : Fin h) : Fin n := ⟨j.val, by omega⟩

/-- Row pairing type of a permutation: the left set. -/
def Pset (hqh : q + h = n) (σ : Equiv.Perm (Fin n)) : Finset (Fin h) :=
  univ.filter (fun j : Fin h => q ≤ j.val ∨ (j.val < q ∧ (σ (topRow hqh j)).val < q))

/-- Row pairing type of a permutation: the right set. -/
def Qset (hqh : q + h = n) (σ : Equiv.Perm (Fin n)) : Finset (Fin h) :=
  univ.filter (fun j : Fin h => q ≤ (σ (botRow hqh j)).val)

lemma card_Qset (hqh : q + h = n) (σ : Equiv.Perm (Fin n)) :
    (Qset hqh σ).card = (univ.filter (fun i : Fin n => ¬ i.val < q ∧ ¬ (σ i).val < q)).card := by
  unfold Qset
  apply Finset.card_bij (fun j _ => botRow hqh j)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨by show ¬ (q + a.val < q); omega, by omega⟩
  · intro a _ b _ hab
    simp only [botRow, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    refine ⟨⟨b.val - q, by omega⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have : botRow hqh ⟨b.val - q, by omega⟩ = b := Fin.ext (by simp [botRow]; omega)
      rw [this]; omega
    · exact Fin.ext (by simp [botRow]; omega)

lemma card_Pset (hqh : q + h = n) (hq : q ≤ h) (σ : Equiv.Perm (Fin n)) :
    (Pset hqh σ).card = (h - q) + stay q σ := by
  unfold Pset stay
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  · congr 1
    · have h1 := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin h))) (fun j : Fin h => j.val < q)
      rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h1
      have : univ.filter (fun j : Fin h => q ≤ j.val) =
          univ.filter (fun j : Fin h => ¬ j.val < q) := by ext j; simp
      rw [this]; omega
    · apply Finset.card_bij (fun j _ => topRow hqh j)
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        exact ⟨ha.1, ha.2⟩
      · intro a _ b _ hab
        simp only [topRow, Fin.mk.injEq] at hab
        exact Fin.ext hab
      · intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        refine ⟨⟨b.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hb.1, hb.2⟩
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact absurd h1 (by omega)

lemma permit_count (hqh : q + h = n) (hq : q ≤ h) (σ : Equiv.Perm (Fin n)) :
    (univ.filter (fun π : Equiv.Perm (Fin h) => ∀ j, j ∈ Pset hqh σ ↔ π j ∈ Qset hqh σ)).card
      * h.choose (q - stay q σ) = h.factorial := by
  have ha := stay_le σ (by omega : q ≤ n)
  have hP := card_Pset hqh hq σ
  have hQ : (Qset hqh σ).card = h - q + stay q σ := by
    rw [card_Qset]; have := stay_complement hqh σ; omega
  rw [card_perm_map_iff _ _ (by rw [hP, hQ]), hP]
  have e : h - (h - q + stay q σ) = q - stay q σ := by omega
  rw [e]
  have := Nat.choose_mul_factorial_mul_factorial (n := h) (k := q - stay q σ) (by omega)
  have e2 : h - (q - stay q σ) = h - q + stay q σ := by omega
  rw [e2] at this
  rw [← this]; ring

lemma tuple_count {m : ℕ} (hqh : q + h = n) (hq : q ≤ h) (σ : Fin m → Equiv.Perm (Fin n)) :
    (univ.filter (fun r : Fin m → Equiv.Perm (Fin h) =>
        ∀ t j, j ∈ Pset hqh (σ t) ↔ r t j ∈ Qset hqh (σ t))).card
      * ∏ t, h.choose (q - stay q (σ t)) = h.factorial ^ m := by
  have e : univ.filter (fun r : Fin m → Equiv.Perm (Fin h) =>
        ∀ t j, j ∈ Pset hqh (σ t) ↔ r t j ∈ Qset hqh (σ t)) =
      Fintype.piFinset (fun t => univ.filter (fun π : Equiv.Perm (Fin h) =>
        ∀ j, j ∈ Pset hqh (σ t) ↔ π j ∈ Qset hqh (σ t))) := by
    ext r; simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
  simp_rw [permit_count hqh hq]
  rw [Finset.prod_const, card_univ, Fintype.card_fin]

end TypeCount


section Cube

variable {n q h : ℕ}

lemma topRow_val (hqh : q + h = n) (j : Fin h) : (topRow hqh j).val = j.val := rfl
lemma botRow_val (hqh : q + h = n) (j : Fin h) : (botRow hqh j).val = q + j.val := rfl

lemma not_lt_botRow (hqh : q + h = n) (j : Fin h) : ¬ (botRow hqh j).val < q := by
  simp [botRow]

lemma botRow_inj (hqh : q + h = n) {i j : Fin h} (e : botRow hqh i = botRow hqh j) : i = j := by
  have := congrArg Fin.val e; simp [botRow] at this; exact Fin.ext this

lemma topRow_inj (hqh : q + h = n) {i j : Fin h} (e : topRow hqh i = topRow hqh j) : i = j := by
  have := congrArg Fin.val e; simp [topRow] at this; exact Fin.ext this

lemma topRow_ne_botRow (hqh : q + h = n) (i j : Fin h) (hi : i.val < q) :
    topRow hqh i ≠ botRow hqh j := by
  intro e; have := congrArg Fin.val e; simp [topRow, botRow] at this; omega

lemma row_cases (hqh : q + h = n) (hq : q ≤ h) (x : Fin n) :
    (∃ j : Fin h, j.val < q ∧ x = topRow hqh j) ∨ (∃ j : Fin h, x = botRow hqh j) := by
  have := x.isLt
  by_cases hx : x.val < q
  · left; exact ⟨⟨x.val, by omega⟩, hx, Fin.ext rfl⟩
  · right; exact ⟨⟨x.val - q, by omega⟩, Fin.ext (by simp [botRow]; omega)⟩

def lowIdx (hqh : q + h = n) (x : Fin n) (hx : ¬ x.val < q) : Fin h :=
  ⟨x.val - q, by have := x.isLt; omega⟩

lemma botRow_lowIdx (hqh : q + h = n) (x : Fin n) (hx : ¬ x.val < q) :
    botRow hqh (lowIdx hqh x hx) = x := Fin.ext (by simp [botRow, lowIdx]; omega)

lemma lowIdx_botRow (hqh : q + h = n) (j : Fin h) (hj : ¬ (botRow hqh j).val < q) :
    lowIdx hqh (botRow hqh j) hj = j := Fin.ext (by simp [botRow, lowIdx])

def Pfun (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (x : Fin n) : Fin n :=
  if hx : x.val < q then x else botRow hqh (π (lowIdx hqh x hx))

lemma Pfun_top (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (x : Fin n) (hx : x.val < q) :
    Pfun hqh π x = x := by simp [Pfun, hx]

lemma Pfun_bot (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (j : Fin h) :
    Pfun hqh π (botRow hqh j) = botRow hqh (π j) := by
  simp [Pfun, not_lt_botRow, lowIdx_botRow]

/-- Row permutation of a draw: top rows fixed, bottom row `q+j` sent to `q+π j`. -/
def Pperm (hqh : q + h = n) (π : Equiv.Perm (Fin h)) : Equiv.Perm (Fin n) where
  toFun := Pfun hqh π
  invFun := Pfun hqh π.symm
  left_inv x := by
    by_cases hx : x.val < q
    · rw [Pfun_top hqh π x hx, Pfun_top hqh π.symm x hx]
    · obtain ⟨j, rfl⟩ : ∃ j, x = botRow hqh j := ⟨lowIdx hqh x hx, (botRow_lowIdx ..).symm⟩
      rw [Pfun_bot, Pfun_bot, Equiv.symm_apply_apply]
  right_inv x := by
    by_cases hx : x.val < q
    · rw [Pfun_top hqh π.symm x hx, Pfun_top hqh π x hx]
    · obtain ⟨j, rfl⟩ : ∃ j, x = botRow hqh j := ⟨lowIdx hqh x hx, (botRow_lowIdx ..).symm⟩
      rw [Pfun_bot, Pfun_bot, Equiv.apply_symm_apply]

lemma Pperm_top (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (x : Fin n) (hx : x.val < q) :
    Pperm hqh π x = x := Pfun_top hqh π x hx

lemma Pperm_bot (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (j : Fin h) :
    Pperm hqh π (botRow hqh j) = botRow hqh (π j) := Pfun_bot hqh π j

lemma Pperm_inv_top (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (x : Fin n) (hx : x.val < q) :
    (Pperm hqh π)⁻¹ x = x := by
  rw [Equiv.Perm.inv_eq_iff_eq, Pperm_top hqh π x hx]

lemma Pperm_inv_bot (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (j : Fin h) :
    (Pperm hqh π)⁻¹ (botRow hqh (π j)) = botRow hqh j := by
  rw [Equiv.Perm.inv_eq_iff_eq, Pperm_bot]

/-- Swap top row `j` with bottom row `q+j` whenever `c j = false`. -/
def epsF (hqh : q + h = n) (hq : q ≤ h) (c : Fin h → Bool) (x : Fin n) : Fin n :=
  if hx : x.val < q then (if c ⟨x.val, by omega⟩ = true then x else botRow hqh ⟨x.val, by omega⟩)
  else if c (lowIdx hqh x hx) = false ∧ (lowIdx hqh x hx).val < q then
    topRow hqh (lowIdx hqh x hx)
  else x

lemma epsF_top (hqh : q + h = n) (hq : q ≤ h) (c : Fin h → Bool) (j : Fin h) (hj : j.val < q) :
    epsF hqh hq c (topRow hqh j) = if c j = true then topRow hqh j else botRow hqh j := by
  have h1 : (topRow hqh j).val < q := hj
  rw [epsF, dif_pos h1]
  rfl

lemma epsF_bot (hqh : q + h = n) (hq : q ≤ h) (c : Fin h → Bool) (j : Fin h) :
    epsF hqh hq c (botRow hqh j) =
      if c j = false ∧ j.val < q then topRow hqh j else botRow hqh j := by
  rw [epsF, dif_neg (not_lt_botRow hqh j)]
  simp only [lowIdx_botRow]

lemma epsF_invol (hqh : q + h = n) (hq : q ≤ h) (c : Fin h → Bool) :
    Function.Involutive (epsF hqh hq c) := by
  intro x
  rcases row_cases hqh hq x with ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
  · rw [epsF_top hqh hq c j hj]
    cases hc : c j
    · rw [if_neg (by simp), epsF_bot, if_pos ⟨hc, hj⟩]
    · rw [if_pos rfl, epsF_top hqh hq c j hj, if_pos hc]
  · rw [epsF_bot]
    by_cases hcond : c j = false ∧ j.val < q
    · rw [if_pos hcond, epsF_top hqh hq c j hcond.2, if_neg (by simp [hcond.1])]
    · rw [if_neg hcond, epsF_bot, if_neg hcond]

def epsP (hqh : q + h = n) (hq : q ≤ h) (c : Fin h → Bool) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm _ (epsF_invol hqh hq c)

lemma epsP_apply (hqh : q + h = n) (hq : q ≤ h) (c : Fin h → Bool) (x : Fin n) :
    epsP hqh hq c x = epsF hqh hq c x := rfl

/-- Column maps keeping top columns on top. -/
def TopPres (q : ℕ) (Γ : Equiv.Perm (Fin n)) : Prop := ∀ x : Fin n, x.val < q ↔ (Γ x).val < q

instance (q : ℕ) : DecidablePred (TopPres (n := n) q) := fun Γ => by
  unfold TopPres; infer_instance

/-- `σ` lies in the cube of the draw `π` and the column map `Γ`. -/
def inCubeCoord (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (Γ σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin h, (j.val < q → ((σ (topRow hqh j) = Γ (topRow hqh j) ∧
      σ (botRow hqh (π j)) = Γ (botRow hqh j)) ∨
      (σ (topRow hqh j) = Γ (botRow hqh j) ∧ σ (botRow hqh (π j)) = Γ (topRow hqh j)))) ∧
    (q ≤ j.val → σ (botRow hqh (π j)) = Γ (botRow hqh j))

instance (hqh : q + h = n) (π : Equiv.Perm (Fin h)) (Γ σ : Equiv.Perm (Fin n)) :
    Decidable (inCubeCoord hqh π Γ σ) := by
  unfold inCubeCoord; infer_instance

lemma tp_top {Γ : Equiv.Perm (Fin n)} (hΓ : TopPres q Γ) (hqh : q + h = n) (j : Fin h)
    (hj : j.val < q) : (Γ (topRow hqh j)).val < q := (hΓ _).1 hj

lemma tp_bot {Γ : Equiv.Perm (Fin n)} (hΓ : TopPres q Γ) (hqh : q + h = n) (j : Fin h) :
    ¬ (Γ (botRow hqh j)).val < q := fun hc => not_lt_botRow hqh j ((hΓ _).2 hc)

lemma cube_unique (hqh : q + h = n) (hq : q ≤ h) {π : Equiv.Perm (Fin h)}
    {Γ Γ' σ : Equiv.Perm (Fin n)} (hΓ : TopPres q Γ) (hΓ' : TopPres q Γ')
    (h1 : inCubeCoord hqh π Γ σ) (h2 : inCubeCoord hqh π Γ' σ) : Γ = Γ' := by
  apply Equiv.ext; intro x
  rcases row_cases hqh hq x with ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
  · rcases (h1 j).1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases (h2 j).1 hj with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · rw [← e1, ← f1]
    · exfalso; have h3 := tp_top hΓ hqh j hj; have h4 := tp_bot hΓ' hqh j
      rw [← e1] at h3; rw [← f1] at h4; exact h4 h3
    · exfalso; have h3 := tp_top hΓ' hqh j hj; have h4 := tp_bot hΓ hqh j
      rw [← f1] at h3; rw [← e1] at h4; exact h4 h3
    · rw [← e2, ← f2]
  · by_cases hj : j.val < q
    · rcases (h1 j).1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases (h2 j).1 hj with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · rw [← e2, ← f2]
      · exfalso; have h3 := tp_top hΓ hqh j hj; have h4 := tp_bot hΓ' hqh j
        rw [← e1] at h3; rw [← f1] at h4; exact h4 h3
      · exfalso; have h3 := tp_top hΓ' hqh j hj; have h4 := tp_bot hΓ hqh j
        rw [← f1] at h3; rw [← e1] at h4; exact h4 h3
      · rw [← e1, ← f1]
    · rw [← (h1 j).2 (by omega), ← (h2 j).2 (by omega)]

lemma mem_Pset (hqh : q + h = n) (σ : Equiv.Perm (Fin n)) (j : Fin h) :
    j ∈ Pset hqh σ ↔ q ≤ j.val ∨ (j.val < q ∧ (σ (topRow hqh j)).val < q) := by
  simp [Pset]

lemma mem_Qset (hqh : q + h = n) (σ : Equiv.Perm (Fin n)) (j : Fin h) :
    j ∈ Qset hqh σ ↔ q ≤ (σ (botRow hqh j)).val := by
  simp [Qset]

lemma permits_of_cube (hqh : q + h = n) {π : Equiv.Perm (Fin h)} {Γ σ : Equiv.Perm (Fin n)}
    (hΓ : TopPres q Γ) (hc : inCubeCoord hqh π Γ σ) :
    ∀ j, j ∈ Pset hqh σ ↔ π j ∈ Qset hqh σ := by
  intro j
  rw [mem_Pset, mem_Qset]
  by_cases hj : j.val < q
  · have t1 := tp_top hΓ hqh j hj; have t2 := tp_bot hΓ hqh j
    rcases (hc j).1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; omega
    · rw [e1, e2]; omega
  · have t2 := tp_bot hΓ hqh j
    rw [(hc j).2 (by omega)]; omega

lemma cube_exists (hqh : q + h = n) (hq : q ≤ h) (π : Equiv.Perm (Fin h))
    (σ : Equiv.Perm (Fin n)) (hp : ∀ j, j ∈ Pset hqh σ ↔ π j ∈ Qset hqh σ) :
    ∃ Γ, TopPres q Γ ∧ inCubeCoord hqh π Γ σ := by
  let c : Fin h → Bool := fun j => decide ((σ (topRow hqh j)).val < q)
  have vt : ∀ j : Fin h, j.val < q → (σ * Pperm hqh π * epsP hqh hq c) (topRow hqh j) =
      if c j = true then σ (topRow hqh j) else σ (botRow hqh (π j)) := by
    intro j hj
    simp only [Equiv.Perm.mul_apply, epsP_apply, epsF_top hqh hq c j hj]
    split_ifs
    · rw [Pperm_top hqh π _ hj]
    · rw [Pperm_bot]
  have vb : ∀ j : Fin h, (σ * Pperm hqh π * epsP hqh hq c) (botRow hqh j) =
      if c j = false ∧ j.val < q then σ (topRow hqh j) else σ (botRow hqh (π j)) := by
    intro j
    simp only [Equiv.Perm.mul_apply, epsP_apply, epsF_bot hqh hq c j]
    split_ifs with hcond
    · rw [Pperm_top hqh π _ hcond.2]
    · rw [Pperm_bot]
  refine ⟨σ * Pperm hqh π * epsP hqh hq c, ?_, ?_⟩
  · intro x
    rcases row_cases hqh hq x with ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
    · rw [vt j hj]
      have hpj := hp j
      rw [mem_Pset, mem_Qset] at hpj
      by_cases hcj : (σ (topRow hqh j)).val < q
      · have : c j = true := by simp [c, hcj]
        rw [if_pos this]; exact ⟨fun _ => hcj, fun _ => hj⟩
      · have : ¬ c j = true := by simp [c, hcj]
        rw [if_neg this]
        constructor
        · intro _; by_contra hc2; push_neg at hc2
          have := hpj.2 hc2; omega
        · intro _; exact hj
    · rw [vb j]
      have hpj := hp j
      rw [mem_Pset, mem_Qset] at hpj
      have hnb := not_lt_botRow hqh j
      by_cases hcond : c j = false ∧ j.val < q
      · rw [if_pos hcond]
        have : ¬ (σ (topRow hqh j)).val < q := by
          have := hcond.1; simpa [c] using this
        exact ⟨fun h' => absurd h' hnb, fun h' => absurd h' this⟩
      · rw [if_neg hcond]
        have hin : q ≤ j.val ∨ (j.val < q ∧ (σ (topRow hqh j)).val < q) := by
          by_cases hj : j.val < q
          · right; refine ⟨hj, ?_⟩
            by_contra hc3
            exact hcond ⟨by simp [c, hc3], hj⟩
          · left; omega
        have := hpj.1 hin
        exact ⟨fun h' => absurd h' hnb, fun h' => by omega⟩
  · intro j
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [vt j hj, vb j]
      cases hcj : c j
      · right; simp [hj]
      · left; simp
    · rw [vb j, if_neg (by omega)]

lemma cube_count (hqh : q + h = n) (hq : q ≤ h) (π : Equiv.Perm (Fin h))
    (σ : Equiv.Perm (Fin n)) :
    (univ.filter (fun γ : {Γ : Equiv.Perm (Fin n) // TopPres q Γ} =>
        inCubeCoord hqh π γ.1 σ)).card =
      if (∀ j, j ∈ Pset hqh σ ↔ π j ∈ Qset hqh σ) then 1 else 0 := by
  by_cases hp : ∀ j, j ∈ Pset hqh σ ↔ π j ∈ Qset hqh σ
  · rw [if_pos hp, Finset.card_eq_one]
    obtain ⟨Γ0, h0, hc0⟩ := cube_exists hqh hq π σ hp
    refine ⟨⟨Γ0, h0⟩, ?_⟩
    ext γ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hγ; exact Subtype.ext (cube_unique hqh hq γ.2 h0 hγ hc0)
    · rintro rfl; exact hc0
  · rw [if_neg hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro γ _ hγ
    exact hp (permits_of_cube hqh γ.2 hγ)

/-- Permitting tuples of draws. -/
def Aset (hqh : q + h = n) {m : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Finset (Fin m → Equiv.Perm (Fin h)) :=
  univ.filter (fun r => ∀ t j, j ∈ Pset hqh (σ t) ↔ r t j ∈ Qset hqh (σ t))

lemma label_count (hqh : q + h = n) (hq : q ≤ h) {m M0 : ℕ}
    (f : Fin M0 → Fin m → Equiv.Perm (Fin h)) (σ : Fin m → Equiv.Perm (Fin n)) :
    (univ.filter (fun l : Fin M0 × (Fin m → {Γ : Equiv.Perm (Fin n) // TopPres q Γ}) =>
        ∀ t, inCubeCoord hqh (f l.1 t) (l.2 t).1 (σ t))).card = hits (Aset hqh σ) f := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  unfold hits
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.card_filter]
  have e : univ.filter (fun g : Fin m → {Γ : Equiv.Perm (Fin n) // TopPres q Γ} =>
        ∀ t, inCubeCoord hqh (f s t) (g t).1 (σ t)) =
      Fintype.piFinset (fun t => univ.filter (fun γ : {Γ : Equiv.Perm (Fin n) // TopPres q Γ} =>
        inCubeCoord hqh (f s t) γ.1 (σ t))) := by
    ext g; simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset]
  simp_rw [cube_count hqh hq]
  rw [Finset.prod_boole]
  simp [Aset]

end Cube

section Draw

lemma good_draw (n q h m b k : ℕ) (hqh : q + h = n) (hq : q ≤ h) (hb : 0 < b)
    (hk : 6 * (b + k) * (m * h + 1) ≤ k ^ 2) :
    ∃ f : Fin ((b + k) * (h.choose (h / 2)) ^ m) → (Fin m → Equiv.Perm (Fin h)),
      ∀ σ : Fin m → Equiv.Perm (Fin n),
        b * (h.choose (h / 2)) ^ m ≤ hits (Aset hqh σ) f * ∏ t, h.choose (q - stay q (σ t)) ∧
        hits (Aset hqh σ) f * ∏ t, h.choose (q - stay q (σ t)) ≤
          (b + 2 * k) * (h.choose (h / 2)) ^ m := by
  set B := h.choose (h / 2) with hB
  set M0 := (b + k) * B ^ m with hM0
  have hRcard : Fintype.card (Fin m → Equiv.Perm (Fin h)) = h.factorial ^ m := by
    simp [Fintype.card_perm]
  have hRpos : 0 < Fintype.card (Fin m → Equiv.Perm (Fin h)) := Fintype.card_pos
  set δ : ℝ := k / (b + k) with hδ
  have hbk : (0 : ℝ) < b + k := by have : (0 : ℝ) < b := by exact_mod_cast hb
                                   positivity
  have hBpos : 0 < B := Nat.choose_pos (by omega)
  let sc : (Fin m → Equiv.Perm (Fin n)) → ℕ := fun σ => ∏ t, h.choose (q - stay q (σ t))
  have hsc_pos : ∀ σ, 0 < sc σ := fun σ => Finset.prod_pos (fun t _ => Nat.choose_pos (by
    have := stay_le (σ t) (by omega : q ≤ n); omega))
  have hsc_le : ∀ σ, sc σ ≤ B ^ m := fun σ => by
    calc sc σ ≤ ∏ _t : Fin m, B := Finset.prod_le_prod' (fun t _ => Nat.choose_le_middle _ _)
      _ = B ^ m := by simp
  have hA : ∀ σ, (Aset hqh σ).card * sc σ = Fintype.card (Fin m → Equiv.Perm (Fin h)) :=
    fun σ => by rw [hRcard]; exact tuple_count hqh hq σ
  -- the mean times the scale is the number of draws
  have hμ : ∀ σ, (M0 : ℝ) * (Aset hqh σ).card / Fintype.card (Fin m → Equiv.Perm (Fin h)) *
      sc σ = M0 := by
    intro σ
    have h1 : ((Aset hqh σ).card : ℝ) * sc σ = Fintype.card (Fin m → Equiv.Perm (Fin h)) := by
      exact_mod_cast hA σ
    have h2 : (0 : ℝ) < Fintype.card (Fin m → Equiv.Perm (Fin h)) := by exact_mod_cast hRpos
    field_simp
    rw [mul_assoc, h1]
  let bad : Finset (Fin m → Equiv.Perm (Fin h)) →
      Finset (Fin M0 → Fin m → Equiv.Perm (Fin h)) := fun A => univ.filter (fun f =>
    (hits A f : ℝ) < (1 - δ) * (M0 * A.card / Fintype.card (Fin m → Equiv.Perm (Fin h))) ∨
      (1 + δ) * (M0 * A.card / Fintype.card (Fin m → Equiv.Perm (Fin h))) < hits A f)
  let ty : (Fin m → Equiv.Perm (Fin n)) → (Fin m → Finset (Fin h) × Finset (Fin h)) :=
    fun σ t => (Pset hqh (σ t), Qset hqh (σ t))
  let Aty : (Fin m → Finset (Fin h) × Finset (Fin h)) → Finset (Fin m → Equiv.Perm (Fin h)) :=
    fun τ => univ.filter (fun r => ∀ t j, j ∈ (τ t).1 ↔ r t j ∈ (τ t).2)
  have hAty : ∀ σ, Aty (ty σ) = Aset hqh σ := fun σ => rfl
  set bnd : ℝ := 2 * Real.exp (-(3 / 2 * (((m * h : ℕ) : ℝ) + 1))) *
    (Fintype.card (Fin m → Equiv.Perm (Fin h)) : ℝ) ^ M0 with hbnd
  have key : ∀ σ, ((bad (Aset hqh σ)).card : ℝ) ≤ bnd := by
    intro σ
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_one hbk]; have : (0 : ℝ) ≤ b := by positivity
      linarith
    have hc := chernoff (Aset hqh σ) M0 hRpos δ (by positivity) hδ1
    refine le_trans hc ?_
    rw [hbnd]
    gcongr
    -- 3/2 (mh+1) ≤ δ² μ / 4
    set μ : ℝ := M0 * (Aset hqh σ).card / Fintype.card (Fin m → Equiv.Perm (Fin h)) with hμdef
    have hμσ := hμ σ
    have hscle : (sc σ : ℝ) ≤ (B : ℝ) ^ m := by exact_mod_cast hsc_le σ
    have hscpos : (0 : ℝ) < sc σ := by exact_mod_cast hsc_pos σ
    have hBm : (0 : ℝ) < (B : ℝ) ^ m := by positivity
    have hM0r : (M0 : ℝ) = (b + k) * (B : ℝ) ^ m := by rw [hM0]; push_cast; ring
    have hμnn : 0 ≤ μ := by positivity
    have hμge : (b + k : ℝ) ≤ μ := by
      have : (b + k : ℝ) * (B : ℝ) ^ m ≤ μ * (B : ℝ) ^ m := by
        rw [← hM0r, ← hμσ]; exact mul_le_mul_of_nonneg_left hscle hμnn
      exact le_of_mul_le_mul_right this hBm
    have hk' : (6 : ℝ) * (b + k) * (((m * h : ℕ) : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk
    have hδμ : δ ^ 2 * (b + k) ≤ δ ^ 2 * μ := mul_le_mul_of_nonneg_left hμge (by positivity)
    have hδbk : δ ^ 2 * (b + k) = (k : ℝ) ^ 2 / (b + k) := by
      rw [hδ]; field_simp
    have : 3 / 2 * (((m * h : ℕ) : ℝ) + 1) ≤ (k : ℝ) ^ 2 / (b + k) / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  let Bad := (univ.image ty).biUnion (fun τ => bad (Aty τ))
  have hTy : ((univ.image ty).card : ℝ) ≤ (4 : ℝ) ^ (m * h) := by
    have h1 : (univ.image ty).card ≤ Fintype.card (Fin m → Finset (Fin h) × Finset (Fin h)) :=
      Finset.card_le_univ _
    have h2 : Fintype.card (Fin m → Finset (Fin h) × Finset (Fin h)) = 4 ^ (m * h) := by
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      rw [← mul_pow, show (2 : ℕ) * 2 = 4 by norm_num, ← pow_mul, mul_comm]
    have : ((univ.image ty).card : ℝ) ≤ ((4 ^ (m * h) : ℕ) : ℝ) := by
      exact_mod_cast h2 ▸ h1
    simpa using this
  have hBad : (Bad.card : ℝ) < Fintype.card (Fin M0 → Fin m → Equiv.Perm (Fin h)) := by
    have h1 : (Bad.card : ℝ) ≤ ∑ τ ∈ univ.image ty, ((bad (Aty τ)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ τ ∈ univ.image ty, ((bad (Aty τ)).card : ℝ) ≤ ∑ _τ ∈ univ.image ty, bnd := by
      apply Finset.sum_le_sum
      intro τ hτ
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hτ
      rw [hAty]; exact key σ
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 := union_numeric (m * h) (3 / 2 * (((m * h : ℕ) : ℝ) + 1)) (by push_cast; linarith)
    have hcard : (Fintype.card (Fin M0 → Fin m → Equiv.Perm (Fin h)) : ℝ) =
        (Fintype.card (Fin m → Equiv.Perm (Fin h)) : ℝ) ^ M0 := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
    have hpos : (0 : ℝ) < (Fintype.card (Fin m → Equiv.Perm (Fin h)) : ℝ) ^ M0 := by
      have : (0 : ℝ) < Fintype.card (Fin m → Equiv.Perm (Fin h)) := by exact_mod_cast hRpos
      positivity
    have hbnd0 : 0 ≤ bnd := by positivity
    rw [hcard]
    calc (Bad.card : ℝ) ≤ ((univ.image ty).card : ℝ) * bnd := h1.trans h2
      _ ≤ (4 : ℝ) ^ (m * h) * bnd := by gcongr
      _ = ((4 : ℝ) ^ (m * h) * (2 * Real.exp (-(3 / 2 * (((m * h : ℕ) : ℝ) + 1))))) *
            (Fintype.card (Fin m → Equiv.Perm (Fin h)) : ℝ) ^ M0 := by rw [hbnd]; ring
      _ < 1 * (Fintype.card (Fin m → Equiv.Perm (Fin h)) : ℝ) ^ M0 := by gcongr
      _ = _ := one_mul _
  obtain ⟨f, hf⟩ : ∃ f, f ∉ Bad := by
    by_contra hcon
    push_neg at hcon
    have : (univ : Finset (Fin M0 → Fin m → Equiv.Perm (Fin h))) ⊆ Bad := fun f _ => hcon f
    have h2 := Finset.card_le_card this
    rw [Finset.card_univ] at h2
    have h3 : (Fintype.card (Fin M0 → Fin m → Equiv.Perm (Fin h)) : ℝ) ≤ Bad.card := by
      exact_mod_cast h2
    linarith
  refine ⟨f, fun σ => ?_⟩
  have hfσ : f ∉ bad (Aset hqh σ) := fun hmem =>
    hf (Finset.mem_biUnion.mpr ⟨ty σ, Finset.mem_image_of_mem _ (mem_univ _), hmem⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_or, not_lt] at hfσ
  obtain ⟨hlo, hhi⟩ := hfσ
  have hμσ := hμ σ
  have hscpos : (0 : ℝ) ≤ sc σ := by positivity
  have hM0r : (M0 : ℝ) = (b + k) * (B : ℝ) ^ m := by rw [hM0]; push_cast; ring
  have e1 : (1 - δ) * (M0 : ℝ) = b * (B : ℝ) ^ m := by
    rw [hM0r, hδ]; field_simp; ring
  have e2 : (1 + δ) * (M0 : ℝ) = (b + 2 * k) * (B : ℝ) ^ m := by
    rw [hM0r, hδ]; field_simp; ring
  constructor
  · have : (b : ℝ) * (B : ℝ) ^ m ≤ (hits (Aset hqh σ) f : ℝ) * sc σ := by
      rw [← e1, ← hμσ]
      have := mul_le_mul_of_nonneg_right hlo hscpos
      linarith
    exact_mod_cast this
  · have : (hits (Aset hqh σ) f : ℝ) * sc σ ≤ (b + 2 * k) * (B : ℝ) ^ m := by
      rw [← e2, ← hμσ]
      have := mul_le_mul_of_nonneg_right hhi hscpos
      linarith
    exact_mod_cast this

end Draw

section Host

variable {d m n q h : ℕ} {L : Type}

abbrev GV (m h : ℕ) := (Fin m × Fin h × Bool) ⊕ Unit
abbrev Vt (d m n h : ℕ) (L : Type) :=
  (Fin d × Fin 3) ⊕ ((Fin m × Fin n × Fin n) ⊕ (L × GV m h))

instance instDecVt [DecidableEq L] : DecidableEq (Vt d m n h L) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)
instance instFinVt [Fintype L] : Fintype (Vt d m n h L) :=
  @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance)

def bitV (i : Fin d) (k : Fin 3) : Vt d m n h L := Sum.inl (i, k)
def portV (t : Fin m) (x y : Fin n) : Vt d m n h L := Sum.inr (Sum.inl (t, x, y))
def gadV (l : L) (g : GV m h) : Vt d m n h L := Sum.inr (Sum.inr (l, g))
def aV (t : Fin m) (j : Fin h) : GV m h := Sum.inl (t, j, true)
def bV (t : Fin m) (j : Fin h) : GV m h := Sum.inl (t, j, false)
def dV : GV m h := Sum.inr ()

def sideS : GV m h → Bool
  | Sum.inl (_, _, β) => !β
  | Sum.inr _ => true

def lit (code : L → Finset (Fin d)) (l : L) (g : GV m h) (i : Fin d) : Vt d m n h L :=
  if i ∈ code l then bitV i 0 else if sideS g = true then bitV i 1 else bitV i 2

inductive Edge (hqh : q + h = n) (code : L → Finset (Fin d))
    (π : L → Fin m → Equiv.Perm (Fin h)) (Γ : L → Fin m → Equiv.Perm (Fin n)) :
    Vt d m n h L → Vt d m n h L → Prop
  | b1 (i : Fin d) : Edge hqh code π Γ (bitV i 0) (bitV i 1)
  | b2 (i : Fin d) : Edge hqh code π Γ (bitV i 0) (bitV i 2)
  | lt (l : L) (g : GV m h) (i : Fin d) : Edge hqh code π Γ (gadV l g) (lit code l g i)
  | ab (l : L) (t : Fin m) (j : Fin h) (hj : j.val < q) :
      Edge hqh code π Γ (gadV l (aV t j)) (gadV l (bV t j))
  | s1 (l : L) (t : Fin m) (j : Fin h) (hj : j.val < q) :
      Edge hqh code π Γ (gadV l (bV t j)) (portV t (topRow hqh j) (Γ l t (topRow hqh j)))
  | s2 (l : L) (t : Fin m) (j : Fin h) :
      Edge hqh code π Γ (gadV l (bV t j))
        (portV t (botRow hqh (π l t j)) (Γ l t (botRow hqh j)))
  | c1 (l : L) (t : Fin m) (j : Fin h) (hj : j.val < q) :
      Edge hqh code π Γ (gadV l (aV t j)) (portV t (topRow hqh j) (Γ l t (botRow hqh j)))
  | c2 (l : L) (t : Fin m) (j : Fin h) (hj : j.val < q) :
      Edge hqh code π Γ (gadV l (aV t j))
        (portV t (botRow hqh (π l t j)) (Γ l t (topRow hqh j)))

def IsCov (hqh : q + h = n) (code : L → Finset (Fin d)) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (X : Finset (Vt d m n h L)) : Prop :=
  ∀ u v, Edge hqh code π Γ u v → u ∈ X ∨ v ∈ X

def wt (Ω : ℕ) : Vt d m n h L → ℕ
  | Sum.inl (_, k) => if k = 0 then 2 * Ω else Ω
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (_, Sum.inl _)) => 3
  | Sum.inr (Sum.inr (_, Sum.inr _)) => 1

def cost (Ω : ℕ) (X : Finset (Vt d m n h L)) : ℕ := ∑ v ∈ X, wt Ω v

lemma wt_pos (Ω : ℕ) (hΩ : 0 < Ω) (v : Vt d m n h L) : 0 < wt Ω v := by
  rcases v with ⟨i, k⟩ | ⟨t, x, y⟩ | ⟨l, ⟨t, j, β⟩ | u⟩ <;> simp only [wt] <;> try omega
  split_ifs <;> omega

variable [Fintype L] [DecidableEq L]

def Rw (X : Finset (Vt d m n h L)) (t : Fin m) (x : Fin n) : ℕ :=
  (univ.filter (fun y : Fin n => (portV t x y : Vt d m n h L) ∈ X)).card

def bitc (Ω : ℕ) (X : Finset (Vt d m n h L)) (i : Fin d) : ℕ :=
  (if (bitV i 0 : Vt d m n h L) ∈ X then 2 * Ω else 0) +
    (if (bitV i 1 : Vt d m n h L) ∈ X then Ω else 0) +
    (if (bitV i 2 : Vt d m n h L) ∈ X then Ω else 0)

def gadS (X : Finset (Vt d m n h L)) (l : L) : ℕ :=
  ∑ t : Fin m, ∑ j : Fin h, ((if gadV l (aV t j) ∈ X then 3 else 0) +
    (if gadV l (bV t j) ∈ X then 3 else 0)) + (if gadV l dV ∈ X then 1 else 0)

lemma cost_split (Ω : ℕ) (X : Finset (Vt d m n h L)) :
    cost Ω X = ∑ i, bitc Ω X i + ∑ t : Fin m, ∑ x : Fin n, Rw X t x + ∑ l, gadS X l := by
  have e0 : ∑ v, (if v ∈ X then wt Ω v else 0) = cost Ω X := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
  rw [← e0]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    Fintype.sum_unique, bitc, Rw, gadS, wt, bitV, portV, gadV, aV, bV, dV]
  simp only [Fin.isValue, ↓reduceIte, add_assoc]
  simp
  rfl

lemma bitc_ge (Ω : ℕ) {hqh : q + h = n} {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)}
    {X : Finset (Vt d m n h L)} (hX : IsCov hqh code π Γ X) (i : Fin d) :
    2 * Ω ≤ bitc Ω X i := by
  have e1 := hX _ _ (Edge.b1 i); have e2 := hX _ _ (Edge.b2 i)
  unfold bitc
  by_cases h0 : (bitV i 0 : Vt d m n h L) ∈ X
  · rw [if_pos h0]; omega
  · rw [if_neg h0, if_pos (e1.resolve_left h0), if_pos (e2.resolve_left h0)]; omega

lemma bitc_clean (Ω : ℕ) {hqh : q + h = n} {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)}
    {X : Finset (Vt d m n h L)} (hX : IsCov hqh code π Γ X) (i : Fin d)
    (hc : (bitV i 0 : Vt d m n h L) ∈ X → (bitV i 1 : Vt d m n h L) ∉ X ∧
      (bitV i 2 : Vt d m n h L) ∉ X) :
    bitc Ω X i = 2 * Ω := by
  have e1 := hX _ _ (Edge.b1 i); have e2 := hX _ _ (Edge.b2 i)
  unfold bitc
  by_cases h0 : (bitV i 0 : Vt d m n h L) ∈ X
  · rw [if_pos h0, if_neg (hc h0).1, if_neg (hc h0).2]; simp
  · rw [if_neg h0, if_pos (e1.resolve_left h0), if_pos (e2.resolve_left h0)]; ring

lemma bitc_unclean (Ω : ℕ) (X : Finset (Vt d m n h L)) (i : Fin d)
    (h0 : (bitV i 0 : Vt d m n h L) ∈ X)
    (h12 : (bitV i 1 : Vt d m n h L) ∈ X ∨ (bitV i 2 : Vt d m n h L) ∈ X) :
    3 * Ω ≤ bitc Ω X i := by
  unfold bitc
  rw [if_pos h0]
  rcases h12 with h1 | h2
  · rw [if_pos h1]; omega
  · rw [if_pos h2]; omega

lemma gadS_full (X : Finset (Vt d m n h L)) (l : L) (hall : ∀ g, gadV l g ∈ X) :
    gadS X l = 6 * m * h + 1 := by
  simp only [gadS, hall, if_true]
  simp
  ring

lemma Rw_pos {X : Finset (Vt d m n h L)} {t : Fin m} {x y : Fin n}
    (hp : (portV t x y : Vt d m n h L) ∈ X) : 1 ≤ Rw X t x :=
  Finset.card_pos.mpr ⟨y, by simp [hp]⟩

lemma Rw_one {X : Finset (Vt d m n h L)} {t : Fin m} {x y0 : Fin n} (h1 : Rw X t x = 1)
    (hp : (portV t x y0 : Vt d m n h L) ∈ X) :
    ∀ y, (portV t x y : Vt d m n h L) ∈ X ↔ y = y0 := by
  unfold Rw at h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have hy0 : y0 ∈ univ.filter (fun y : Fin n => (portV t x y : Vt d m n h L) ∈ X) := by
    simp [hp]
  rw [ha, mem_singleton] at hy0
  intro y; constructor
  · intro hy
    have : y ∈ univ.filter (fun y : Fin n => (portV t x y : Vt d m n h L) ∈ X) := by simp [hy]
    rw [ha, mem_singleton] at this; rw [this, hy0]
  · rintro rfl; exact hp

def canon (hqh : q + h = n) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (X : Finset (Vt d m n h L)) (l : L) (t : Fin m)
    (j : Fin h) : Prop :=
  (j.val < q → (gadV l (aV t j) ∈ X ∧ gadV l (bV t j) ∉ X ∧
      (∀ y, (portV t (topRow hqh j) y : Vt d m n h L) ∈ X ↔ y = Γ l t (topRow hqh j)) ∧
      (∀ y, (portV t (botRow hqh (π l t j)) y : Vt d m n h L) ∈ X ↔ y = Γ l t (botRow hqh j))) ∨
    (gadV l (aV t j) ∉ X ∧ gadV l (bV t j) ∈ X ∧
      (∀ y, (portV t (topRow hqh j) y : Vt d m n h L) ∈ X ↔ y = Γ l t (botRow hqh j)) ∧
      (∀ y, (portV t (botRow hqh (π l t j)) y : Vt d m n h L) ∈ X ↔
        y = Γ l t (topRow hqh j)))) ∧
  (q ≤ j.val → gadV l (aV t j) ∉ X ∧ gadV l (bV t j) ∉ X ∧
      ∀ y, (portV t (botRow hqh (π l t j)) y : Vt d m n h L) ∈ X ↔ y = Γ l t (botRow hqh j))

def Gblk (hqh : q + h = n) (π : L → Fin m → Equiv.Perm (Fin h)) (X : Finset (Vt d m n h L))
    (l : L) (t : Fin m) (j : Fin h) : ℕ :=
  (if j.val < q then Rw X t (topRow hqh j) else 0) + Rw X t (botRow hqh (π l t j)) +
    ((if gadV l (aV t j) ∈ X then 3 else 0) + (if gadV l (bV t j) ∈ X then 3 else 0))

lemma blk {hqh : q + h = n} {code : L → Finset (Fin d)} {π : L → Fin m → Equiv.Perm (Fin h)}
    {Γ : L → Fin m → Equiv.Perm (Fin n)} {X : Finset (Vt d m n h L)}
    (hX : IsCov hqh code π Γ X) (l : L) (t : Fin m) (j : Fin h) :
    (if j.val < q then 5 else 1) ≤ Gblk hqh π X l t j ∧
      (Gblk hqh π X l t j ≤ (if j.val < q then 5 else 1) → canon hqh π Γ X l t j) := by
  have es2 := hX _ _ (Edge.s2 l t j)
  unfold Gblk canon
  by_cases hj : j.val < q
  · have eab := hX _ _ (Edge.ab l t j hj)
    have es1 := hX _ _ (Edge.s1 l t j hj)
    have ec1 := hX _ _ (Edge.c1 l t j hj)
    have ec2 := hX _ _ (Edge.c2 l t j hj)
    simp only [if_pos hj]
    by_cases ha : gadV l (aV t j) ∈ X <;> by_cases hb : gadV l (bV t j) ∈ X
    · simp only [if_pos ha, if_pos hb]
      exact ⟨by omega, fun h' => (by omega : False).elim⟩
    · have p1 := es1.resolve_left hb
      have p2 := es2.resolve_left hb
      have r1 := Rw_pos p1
      have r2 := Rw_pos p2
      simp only [if_pos ha, if_neg hb]
      refine ⟨by omega, fun h' => ⟨fun _ => Or.inl ⟨ha, hb, Rw_one (by omega) p1,
        Rw_one (by omega) p2⟩, fun h2 => absurd hj (by omega)⟩⟩
    · have p1 := ec1.resolve_left ha
      have p2 := ec2.resolve_left ha
      have r1 := Rw_pos p1
      have r2 := Rw_pos p2
      simp only [if_neg ha, if_pos hb]
      refine ⟨by omega, fun h' => ⟨fun _ => Or.inr ⟨ha, hb, Rw_one (by omega) p1,
        Rw_one (by omega) p2⟩, fun h2 => absurd hj (by omega)⟩⟩
    · exfalso; rcases eab with e | e
      · exact ha e
      · exact hb e
  · simp only [if_neg hj]
    by_cases ha : gadV l (aV t j) ∈ X <;> by_cases hb : gadV l (bV t j) ∈ X
    · simp only [if_pos ha, if_pos hb]; exact ⟨by omega, fun h' => (by omega : False).elim⟩
    · simp only [if_pos ha, if_neg hb]; exact ⟨by omega, fun h' => (by omega : False).elim⟩
    · simp only [if_neg ha, if_pos hb]; exact ⟨by omega, fun h' => (by omega : False).elim⟩
    · have p2 := es2.resolve_left hb
      have r2 := Rw_pos p2
      simp only [if_neg ha, if_neg hb]
      refine ⟨by omega, fun h' => ⟨fun h2 => absurd h2 hj, fun _ => ⟨ha, hb,
        Rw_one (by omega) p2⟩⟩⟩

omit [Fintype L] [DecidableEq L] in
lemma row_sum (hqh : q + h = n) (hq : q ≤ h) (π : Equiv.Perm (Fin h)) (F : Fin n → ℕ) :
    ∑ x, F x = ∑ j : Fin h,
      ((if j.val < q then F (topRow hqh j) else 0) + F (botRow hqh (π j))) := by
  have e1 : ∑ j : Fin h, F (botRow hqh (π j)) = ∑ j : Fin h, F (botRow hqh j) :=
    Equiv.sum_comp π (fun j => F (botRow hqh j))
  rw [Finset.sum_add_distrib, e1,
    ← Finset.sum_filter_add_sum_filter_not univ (fun x : Fin n => x.val < q)]
  congr 1
  · rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun j _ => topRow hqh j)
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ hab; exact topRow_inj hqh hab
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨⟨x.val, by omega⟩, by simp [hx], Fin.ext rfl⟩
    · intro j _; rfl
  · symm
    apply Finset.sum_bij (fun j _ => botRow hqh j)
    · intro j _; simp only [mem_filter, mem_univ, true_and]; exact not_lt_botRow hqh j
    · intro a _ b _ hab; exact botRow_inj hqh hab
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨lowIdx hqh x hx, mem_univ _, botRow_lowIdx hqh x hx⟩
    · intro j _; rfl

lemma free_lb {hqh : q + h = n} (hq : q ≤ h) {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)}
    {X : Finset (Vt d m n h L)} (hX : IsCov hqh code π Γ X) (l : L) (t : Fin m) :
    4 * q + h ≤ ∑ j, Gblk hqh π X l t j ∧
      (∑ j, Gblk hqh π X l t j ≤ 4 * q + h → ∀ j, canon hqh π Γ X l t j) := by
  have hbase : ∑ j : Fin h, (if j.val < q then 5 else 1) = 4 * q + h := by
    have hc1 : (univ.filter (fun j : Fin h => j.val < q)).card = q := by
      rw [Fin.card_filter_val_lt]; omega
    have hc2 : (univ.filter (fun j : Fin h => ¬ j.val < q)).card = h - q := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin h)))
        (fun j : Fin h => j.val < q)
      rw [card_univ, Fintype.card_fin, hc1] at this; omega
    rw [Finset.sum_ite, sum_const, sum_const, hc1, hc2, smul_eq_mul, smul_eq_mul]; omega
  have hle : ∀ j, (if j.val < q then 5 else 1) ≤ Gblk hqh π X l t j :=
    fun j => (blk hX l t j).1
  constructor
  · rw [← hbase]; exact Finset.sum_le_sum (fun j _ => hle j)
  · intro hs j
    have heq : ∑ j : Fin h, (if j.val < q then 5 else 1) = ∑ j, Gblk hqh π X l t j :=
      le_antisymm (Finset.sum_le_sum (fun j _ => hle j)) (by rw [hbase]; exact hs)
    have := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp heq j (mem_univ _)
    exact (blk hX l t j).2 this.ge

lemma free_split (hqh : q + h = n) (hq : q ≤ h) (π : L → Fin m → Equiv.Perm (Fin h))
    (X : Finset (Vt d m n h L)) (l : L) :
    ∑ t : Fin m, ∑ x : Fin n, Rw X t x + gadS X l =
      ∑ t, ∑ j, Gblk hqh π X l t j + (if gadV l dV ∈ X then 1 else 0) := by
  unfold gadS Gblk
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro t _
  rw [row_sum hqh hq (π l t) (Rw X t), ← Finset.sum_add_distrib]

def Wl (m h : ℕ) : ℕ := 6 * m * h + 1
def Om (L : Type) [Fintype L] (m h : ℕ) : ℕ := Fintype.card L * Wl m h + 1
def cstar (L : Type) [Fintype L] (d m q h : ℕ) : ℕ :=
  2 * Om L m h * d + (Fintype.card L - 1) * Wl m h + m * (4 * q + h)

lemma sub_one_mul_add (c W : ℕ) (hc : 1 ≤ c) : (c - 1) * W + W = c * W := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le hc
  simp; ring

lemma sum_erase_const (l : L) (f : L → ℕ) (c : ℕ) (hf : ∀ l', l' ≠ l → f l' = c) :
    ∑ l', f l' = f l + (Fintype.card L - 1) * c := by
  rw [← Finset.add_sum_erase _ _ (mem_univ l)]
  congr 1
  rw [Finset.sum_congr rfl (fun l' hl' => hf l' (Finset.ne_of_mem_erase hl')), sum_const,
    card_erase_of_mem (mem_univ l), card_univ, smul_eq_mul]

def inK (hqh : q + h = n) (code : L → Finset (Fin d)) (Γ : L → Fin m → Equiv.Perm (Fin n))
    (l : L) (σ : Fin m → Equiv.Perm (Fin n)) : Vt d m n h L → Prop
  | Sum.inl (i, k) => if k = 0 then i ∈ code l else i ∉ code l
  | Sum.inr (Sum.inl (t, x, y)) => σ t x = y
  | Sum.inr (Sum.inr (l', Sum.inl (t, j, β))) =>
      l' ≠ l ∨ (j.val < q ∧ (β = true ↔ σ t (topRow hqh j) = Γ l t (topRow hqh j)))
  | Sum.inr (Sum.inr (l', Sum.inr _)) => l' ≠ l

open Classical in
/-- The optimal cover of label `l` reading `σ`. -/
noncomputable def K (hqh : q + h = n) (code : L → Finset (Fin d))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (σ : Fin m → Equiv.Perm (Fin n)) :
    Finset (Vt d m n h L) :=
  univ.filter (inK hqh code Γ l σ)

section KMem
variable {hqh : q + h = n} {code : L → Finset (Fin d)} {Γ : L → Fin m → Equiv.Perm (Fin n)}
  {l : L} {σ : Fin m → Equiv.Perm (Fin n)}

lemma mem_K_bit0 (i : Fin d) : (bitV i 0 : Vt d m n h L) ∈ K hqh code Γ l σ ↔ i ∈ code l := by
  simp [K, inK, bitV]
lemma mem_K_bit1 (i : Fin d) : (bitV i 1 : Vt d m n h L) ∈ K hqh code Γ l σ ↔ i ∉ code l := by
  simp [K, inK, bitV]
lemma mem_K_bit2 (i : Fin d) : (bitV i 2 : Vt d m n h L) ∈ K hqh code Γ l σ ↔ i ∉ code l := by
  simp [K, inK, bitV]
lemma mem_K_port (t : Fin m) (x y : Fin n) :
    (portV t x y : Vt d m n h L) ∈ K hqh code Γ l σ ↔ σ t x = y := by
  simp [K, inK, portV]
lemma mem_K_a (l' : L) (t : Fin m) (j : Fin h) :
    (gadV l' (aV t j) : Vt d m n h L) ∈ K hqh code Γ l σ ↔
      l' ≠ l ∨ (j.val < q ∧ σ t (topRow hqh j) = Γ l t (topRow hqh j)) := by
  simp [K, inK, gadV, aV]
lemma mem_K_b (l' : L) (t : Fin m) (j : Fin h) :
    (gadV l' (bV t j) : Vt d m n h L) ∈ K hqh code Γ l σ ↔
      l' ≠ l ∨ (j.val < q ∧ σ t (topRow hqh j) ≠ Γ l t (topRow hqh j)) := by
  simp [K, inK, gadV, bV]
lemma mem_K_d (l' : L) : (gadV l' dV : Vt d m n h L) ∈ K hqh code Γ l σ ↔ l' ≠ l := by
  simp [K, inK, gadV, dV]
lemma mem_K_ne {l' : L} (hne : l' ≠ l) (g : GV m h) :
    (gadV l' g : Vt d m n h L) ∈ K hqh code Γ l σ := by
  rcases g with ⟨t, j, β⟩ | u
  · simp [K, inK, gadV, hne]
  · simp [K, inK, gadV, hne]

end KMem

def sig (hqh : q + h = n) (hq : q ≤ h) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (c : Fin m → Fin h → Bool) :
    Fin m → Equiv.Perm (Fin n) :=
  fun t => Γ l t * epsP hqh hq (c t) * (Pperm hqh (π l t))⁻¹

lemma sig_top (hqh : q + h = n) (hq : q ≤ h) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (c : Fin m → Fin h → Bool) (t : Fin m)
    (j : Fin h) (hj : j.val < q) :
    sig hqh hq π Γ l c t (topRow hqh j) =
      if c t j = true then Γ l t (topRow hqh j) else Γ l t (botRow hqh j) := by
  simp only [sig, Equiv.Perm.mul_apply, Pperm_inv_top hqh (π l t) (topRow hqh j) hj, epsP_apply,
    epsF_top hqh hq _ j hj]
  split_ifs <;> rfl

lemma sig_bot (hqh : q + h = n) (hq : q ≤ h) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (c : Fin m → Fin h → Bool) (t : Fin m)
    (j : Fin h) :
    sig hqh hq π Γ l c t (botRow hqh (π l t j)) =
      if c t j = false ∧ j.val < q then Γ l t (topRow hqh j) else Γ l t (botRow hqh j) := by
  simp only [sig, Equiv.Perm.mul_apply, Pperm_inv_bot, epsP_apply, epsF_bot hqh hq]
  split_ifs <;> rfl

lemma sig_cube (hqh : q + h = n) (hq : q ≤ h) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (c : Fin m → Fin h → Bool) :
    ∀ t, inCubeCoord hqh (π l t) (Γ l t) (sig hqh hq π Γ l c t) := by
  intro t j
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [sig_top hqh hq π Γ l c t j hj, sig_bot]
    cases hc : c t j
    · right; simp [hj]
    · left; simp
  · rw [sig_bot, if_neg (by omega)]

lemma K_cov (hqh : q + h = n) (code : L → Finset (Fin d)) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (σ : Fin m → Equiv.Perm (Fin n))
    (hσ : ∀ t, inCubeCoord hqh (π l t) (Γ l t) (σ t)) :
    IsCov hqh code π Γ (K hqh code Γ l σ) := by
  intro u v e
  cases e with
  | b1 i =>
    by_cases hi : i ∈ code l
    · left; rw [mem_K_bit0]; exact hi
    · right; rw [mem_K_bit1]; exact hi
  | b2 i =>
    by_cases hi : i ∈ code l
    · left; rw [mem_K_bit0]; exact hi
    · right; rw [mem_K_bit2]; exact hi
  | lt l' g i =>
    by_cases hll : l' = l
    · rw [hll]; right; unfold lit
      split_ifs with h1 h2
      · rw [mem_K_bit0]; exact h1
      · rw [mem_K_bit1]; exact h1
      · rw [mem_K_bit2]; exact h1
    · left; exact mem_K_ne hll g
  | ab l' t j hj =>
    by_cases hll : l' = l
    · rw [hll, mem_K_a, mem_K_b]
      by_cases he : σ t (topRow hqh j) = Γ l t (topRow hqh j)
      · left; right; exact ⟨hj, he⟩
      · right; right; exact ⟨hj, he⟩
    · left; exact mem_K_ne hll _
  | s1 l' t j hj =>
    by_cases hll : l' = l
    · rw [hll, mem_K_b, mem_K_port]
      by_cases he : σ t (topRow hqh j) = Γ l t (topRow hqh j)
      · right; exact he
      · left; right; exact ⟨hj, he⟩
    · left; exact mem_K_ne hll _
  | s2 l' t j =>
    by_cases hll : l' = l
    · rw [hll, mem_K_b, mem_K_port]
      by_cases hj : j.val < q
      · by_cases he : σ t (topRow hqh j) = Γ l t (topRow hqh j)
        · right
          rcases (hσ t j).1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact e2
          · exfalso; rw [e1] at he
            exact topRow_ne_botRow hqh j j hj ((Γ l t).injective he).symm
        · left; right; exact ⟨hj, he⟩
      · right; exact (hσ t j).2 (by omega)
    · left; exact mem_K_ne hll _
  | c1 l' t j hj =>
    by_cases hll : l' = l
    · rw [hll, mem_K_a, mem_K_port]
      by_cases he : σ t (topRow hqh j) = Γ l t (topRow hqh j)
      · left; right; exact ⟨hj, he⟩
      · right
        rcases (hσ t j).1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact absurd e1 he
        · exact e1
    · left; exact mem_K_ne hll _
  | c2 l' t j hj =>
    by_cases hll : l' = l
    · rw [hll, mem_K_a, mem_K_port]
      by_cases he : σ t (topRow hqh j) = Γ l t (topRow hqh j)
      · left; right; exact ⟨hj, he⟩
      · right
        rcases (hσ t j).1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact absurd e1 he
        · exact e2
    · left; exact mem_K_ne hll _

lemma cost_K (hqh : q + h = n) (hq : q ≤ h) (code : L → Finset (Fin d))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) (l : L) (σ : Fin m → Equiv.Perm (Fin n)) :
    cost (Om L m h) (K hqh code Γ l σ) = cstar L d m q h := by
  rw [cost_split]
  have hb : ∀ i, bitc (Om L m h) (K hqh code Γ l σ) i = 2 * Om L m h := by
    intro i; unfold bitc
    simp only [mem_K_bit0, mem_K_bit1, mem_K_bit2]
    by_cases hi : i ∈ code l
    · simp [hi]
    · simp [hi]; ring
  have hp : ∀ t x, Rw (K hqh code Γ l σ) t x = 1 := by
    intro t x; unfold Rw; simp only [mem_K_port]
    rw [Finset.card_eq_one]; exact ⟨σ t x, by ext y; simp [eq_comm]⟩
  have hgt : ∀ t j, ((if gadV l (aV t j) ∈ K hqh code Γ l σ then 3 else 0) +
      (if gadV l (bV t j) ∈ K hqh code Γ l σ then 3 else 0)) = if j.val < q then 3 else 0 := by
    intro t j
    by_cases hj : j.val < q <;> by_cases he : σ t (topRow hqh j) = Γ l t (topRow hqh j) <;>
      simp [mem_K_a, mem_K_b, hj, he]
  have hj3 : ∑ j : Fin h, (if j.val < q then 3 else 0) = 3 * q := by
    rw [← Finset.sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul,
      Nat.min_eq_right hq]; ring
  have hd : (gadV l dV : Vt d m n h L) ∉ K hqh code Γ l σ := by rw [mem_K_d]; simp
  have hgl : gadS (K hqh code Γ l σ) l = m * (3 * q) := by
    unfold gadS
    rw [if_neg hd]
    simp only [hgt, hj3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
  have hgo : ∀ l', l' ≠ l → gadS (K hqh code Γ l σ) l' = Wl m h :=
    fun l' hne => gadS_full _ _ (mem_K_ne hne)
  rw [sum_erase_const l _ _ hgo, hgl]
  simp only [hb, hp, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  unfold cstar
  obtain rfl : n = q + h := hqh.symm
  ring

end Host

section Main

variable {d m n q h : ℕ} {L : Type} [Fintype L] [DecidableEq L]

lemma X_eq_K (hqh : q + h = n) (hq : q ≤ h) (code : L → Finset (Fin d))
    (π : L → Fin m → Equiv.Perm (Fin h)) (Γ : L → Fin m → Equiv.Perm (Fin n))
    (X : Finset (Vt d m n h L)) (l : L) (hX : IsCov hqh code π Γ X)
    (hclean : ∀ i, (bitV i 0 : Vt d m n h L) ∈ X → (bitV i 1 : Vt d m n h L) ∉ X ∧
      (bitV i 2 : Vt d m n h L) ∉ X)
    (hl : ∀ i, i ∈ code l ↔ (bitV i 0 : Vt d m n h L) ∈ X)
    (hoth : ∀ l', l' ≠ l → ∀ g, (gadV l' g : Vt d m n h L) ∈ X)
    (hdum : (gadV l dV : Vt d m n h L) ∉ X)
    (hcanon : ∀ t j, canon hqh π Γ X l t j) :
    X = K hqh code Γ l
      (sig hqh hq π Γ l (fun t j => decide ((gadV l (aV t j) : Vt d m n h L) ∈ X))) := by
  set c : Fin m → Fin h → Bool :=
    fun t j => decide ((gadV l (aV t j) : Vt d m n h L) ∈ X) with hc
  have hcT : ∀ t j, (gadV l (aV t j) : Vt d m n h L) ∈ X → c t j = true :=
    fun t j ha => by simp [hc, ha]
  have hcF : ∀ t j, (gadV l (aV t j) : Vt d m n h L) ∉ X → c t j = false :=
    fun t j ha => by simp [hc, ha]
  have hne : ∀ t (j : Fin h), j.val < q → Γ l t (botRow hqh j) ≠ Γ l t (topRow hqh j) :=
    fun t j hj e => topRow_ne_botRow hqh j j hj ((Γ l t).injective e).symm
  ext v
  rcases v with ⟨i, k⟩ | ⟨t, x, y⟩ | ⟨l', g⟩
  · fin_cases k
    · show (bitV i 0 : Vt d m n h L) ∈ X ↔
        (bitV i 0 : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
      rw [mem_K_bit0, hl]
    · show (bitV i 1 : Vt d m n h L) ∈ X ↔
        (bitV i 1 : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
      rw [mem_K_bit1, hl]
      have e := hX _ _ (Edge.b1 i)
      exact ⟨fun h1 h0 => (hclean i h0).1 h1, fun h0 => e.resolve_left h0⟩
    · show (bitV i 2 : Vt d m n h L) ∈ X ↔
        (bitV i 2 : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
      rw [mem_K_bit2, hl]
      have e := hX _ _ (Edge.b2 i)
      exact ⟨fun h1 h0 => (hclean i h0).2 h1, fun h0 => e.resolve_left h0⟩
  · show (portV t x y : Vt d m n h L) ∈ X ↔
      (portV t x y : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
    rw [mem_K_port]
    rcases row_cases hqh hq x with ⟨j, hj, rfl⟩ | ⟨j', rfl⟩
    · rw [sig_top hqh hq π Γ l c t j hj]
      rcases (hcanon t j).1 hj with ⟨ha, hb, r1, r2⟩ | ⟨ha, hb, r1, r2⟩
      · rw [if_pos (hcT t j ha), r1 y, eq_comm]
      · rw [if_neg (by simp [hcF t j ha]), r1 y, eq_comm]
    · obtain ⟨j, rfl⟩ : ∃ j, j' = π l t j := ⟨(π l t).symm j', by simp⟩
      rw [sig_bot]
      by_cases hj : j.val < q
      · rcases (hcanon t j).1 hj with ⟨ha, hb, r1, r2⟩ | ⟨ha, hb, r1, r2⟩
        · rw [if_neg (by simp [hcT t j ha]), r2 y, eq_comm]
        · rw [if_pos ⟨hcF t j ha, hj⟩, r2 y, eq_comm]
      · obtain ⟨ha, hb, r2⟩ := (hcanon t j).2 (by omega)
        rw [if_neg (fun h' => hj h'.2), r2 y, eq_comm]
  · show (gadV l' g : Vt d m n h L) ∈ X ↔
      (gadV l' g : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
    by_cases hll : l' = l
    · rw [hll]
      rcases g with ⟨t, j, β⟩ | u
      · cases β
        · show (gadV l (bV t j) : Vt d m n h L) ∈ X ↔
            (gadV l (bV t j) : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
          rw [mem_K_b]
          by_cases hj : j.val < q
          · rw [sig_top hqh hq π Γ l c t j hj]
            rcases (hcanon t j).1 hj with ⟨ha, hb, -, -⟩ | ⟨ha, hb, -, -⟩
            · rw [if_pos (hcT t j ha)]; simp [hb]
            · rw [if_neg (by simp [hcF t j ha])]
              simp [hb, hj, hne t j hj]
          · obtain ⟨ha, hb, -⟩ := (hcanon t j).2 (by omega)
            simp [hb, hj]
        · show (gadV l (aV t j) : Vt d m n h L) ∈ X ↔
            (gadV l (aV t j) : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
          rw [mem_K_a]
          by_cases hj : j.val < q
          · rw [sig_top hqh hq π Γ l c t j hj]
            rcases (hcanon t j).1 hj with ⟨ha, hb, -, -⟩ | ⟨ha, hb, -, -⟩
            · rw [if_pos (hcT t j ha)]; simp [ha, hj]
            · rw [if_neg (by simp [hcF t j ha])]
              simp [ha, hne t j hj]
          · obtain ⟨ha, hb, -⟩ := (hcanon t j).2 (by omega)
            simp [ha, hj]
      · cases u
        show (gadV l dV : Vt d m n h L) ∈ X ↔
          (gadV l dV : Vt d m n h L) ∈ K hqh code Γ l (sig hqh hq π Γ l c)
        rw [mem_K_d]; simp [hdum]
    · exact ⟨fun _ => mem_K_ne hll g, fun _ => hoth l' hll g⟩

theorem main_lb (hqh : q + h = n) (hq : q ≤ h) (code : L → Finset (Fin d))
    (hcode : Function.Injective code) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) [Nonempty L]
    (X : Finset (Vt d m n h L)) (hX : IsCov hqh code π Γ X) :
    cstar L d m q h ≤ cost (Om L m h) X ∧
      (cost (Om L m h) X ≤ cstar L d m q h →
        ∃ l c, X = K hqh code Γ l (sig hqh hq π Γ l c)) := by
  have hsplit := cost_split (Om L m h) X
  have hWl : m * (4 * q + h) < Wl m h := by
    unfold Wl
    have h1 : m * (4 * q + h) ≤ m * (6 * h) := Nat.mul_le_mul_left _ (by omega)
    have e : 6 * m * h = m * (6 * h) := by ring
    omega
  have hcardL : 1 ≤ Fintype.card L := Fintype.card_pos
  have hsub := sub_one_mul_add (Fintype.card L) (Wl m h) hcardL
  have hΩbig : (Fintype.card L - 1) * Wl m h + m * (4 * q + h) < Om L m h := by
    unfold Om; omega
  by_cases hclean : ∀ i, (bitV i 0 : Vt d m n h L) ∈ X → (bitV i 1 : Vt d m n h L) ∉ X ∧
      (bitV i 2 : Vt d m n h L) ∉ X
  · have hbits : ∑ i, bitc (Om L m h) X i = 2 * Om L m h * d := by
      rw [Finset.sum_congr rfl (fun i _ => bitc_clean (Om L m h) hX i (hclean i)), sum_const,
        card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hforce : ∀ l', ¬ (∀ i, i ∈ code l' ↔ (bitV i 0 : Vt d m n h L) ∈ X) →
        ∀ g, (gadV l' g : Vt d m n h L) ∈ X := by
      intro l' hnot g
      by_contra hg
      apply hnot
      intro i
      have e := (hX _ _ (Edge.lt l' g i)).resolve_left hg
      unfold lit at e
      by_cases hi : i ∈ code l'
      · rw [if_pos hi] at e; exact ⟨fun _ => e, fun _ => hi⟩
      · rw [if_neg hi] at e
        have h0 : (bitV i 0 : Vt d m n h L) ∉ X := by
          intro h0; have := hclean i h0
          split_ifs at e
          · exact this.1 e
          · exact this.2 e
        exact ⟨fun h' => absurd h' hi, fun h' => absurd h' h0⟩
    by_cases hex : ∃ l, ∀ i, i ∈ code l ↔ (bitV i 0 : Vt d m n h L) ∈ X
    · obtain ⟨l, hl⟩ := hex
      have hoth : ∀ l', l' ≠ l → ∀ g, (gadV l' g : Vt d m n h L) ∈ X := by
        intro l' hne
        apply hforce
        intro hall; apply hne; apply hcode; ext i; rw [hall i, hl i]
      have hsumL : ∑ l', gadS X l' = gadS X l + (Fintype.card L - 1) * Wl m h :=
        sum_erase_const l _ _ (fun l' hne => gadS_full X l' (hoth l' hne))
      have hfs := free_split hqh hq π X l
      have hfree := fun t => free_lb hq hX l t
      have hsumt : m * (4 * q + h) ≤ ∑ t, ∑ j, Gblk hqh π X l t j := by
        calc m * (4 * q + h) = ∑ _t : Fin m, (4 * q + h) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun t _ => (hfree t).1)
      have hcost : cost (Om L m h) X = 2 * Om L m h * d +
          (∑ t, ∑ j, Gblk hqh π X l t j + (if (gadV l dV : Vt d m n h L) ∈ X then 1 else 0)) +
          (Fintype.card L - 1) * Wl m h := by
        rw [hsplit, hbits, hsumL]; omega
      refine ⟨by rw [hcost]; unfold cstar; omega, fun hle => ?_⟩
      rw [hcost] at hle; unfold cstar at hle
      have hdum : (gadV l dV : Vt d m n h L) ∉ X := by
        intro hd; rw [if_pos hd] at hle; omega
      have hS : ∑ t, ∑ j, Gblk hqh π X l t j ≤ ∑ _t : Fin m, (4 * q + h) := by
        simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        rw [if_neg hdum] at hle; omega
      have hteq := le_antisymm hS (Finset.sum_le_sum (fun t _ => (hfree t).1))
      have hcanon : ∀ t j, canon hqh π Γ X l t j := by
        intro t
        apply (hfree t).2
        exact ((Finset.sum_eq_sum_iff_of_le (fun t _ => (hfree t).1)).mp hteq.symm t
          (mem_univ t)).symm.le
      exact ⟨l, _, X_eq_K hqh hq code π Γ X l hX hclean hl hoth hdum hcanon⟩
    · have hall : ∑ l', gadS X l' = Fintype.card L * Wl m h := by
        rw [Finset.sum_congr rfl (fun l' _ => gadS_full X l' (hforce l' (fun hl' => hex ⟨l', hl'⟩))),
          sum_const, card_univ, smul_eq_mul]; rfl
      have : cstar L d m q h < cost (Om L m h) X := by
        rw [hsplit, hbits, hall]; unfold cstar; omega
      exact ⟨this.le, fun h' => absurd h' (not_le.mpr this)⟩
  · have hb : 2 * Om L m h * d + Om L m h ≤ ∑ i, bitc (Om L m h) X i := by
      obtain ⟨i0, hi0⟩ := not_forall.mp hclean
      have h0 : (bitV i0 0 : Vt d m n h L) ∈ X := by
        by_contra hc; exact hi0 (fun h' => absurd h' hc)
      have h12 : (bitV i0 1 : Vt d m n h L) ∈ X ∨ (bitV i0 2 : Vt d m n h L) ∈ X := by
        by_contra hc; push_neg at hc; exact hi0 (fun _ => hc)
      have h3 := bitc_unclean (Om L m h) X i0 h0 h12
      calc 2 * Om L m h * d + Om L m h =
            ∑ i : Fin d, (2 * Om L m h + if i = i0 then Om L m h else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (mem_univ _), sum_const,
              card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ ≤ ∑ i, bitc (Om L m h) X i := Finset.sum_le_sum (fun i _ => by
            by_cases hi : i = i0
            · subst hi; rw [if_pos rfl]; omega
            · simp only [if_neg hi, add_zero]; exact bitc_ge (Om L m h) hX i)
    have : cstar L d m q h < cost (Om L m h) X := by
      rw [hsplit]; unfold cstar; omega
    exact ⟨this.le, fun h' => absurd h' (not_le.mpr this)⟩

theorem opt_iff (hqh : q + h = n) (hq : q ≤ h) (code : L → Finset (Fin d))
    (hcode : Function.Injective code) (π : L → Fin m → Equiv.Perm (Fin h))
    (Γ : L → Fin m → Equiv.Perm (Fin n)) [Nonempty L] (X : Finset (Vt d m n h L)) :
    (IsCov hqh code π Γ X ∧ ∀ Y, IsCov hqh code π Γ Y → cost (Om L m h) X ≤ cost (Om L m h) Y) ↔
      ∃ l σ, (∀ t, inCubeCoord hqh (π l t) (Γ l t) (σ t)) ∧ X = K hqh code Γ l σ := by
  constructor
  · rintro ⟨hX, hmin⟩
    obtain ⟨l0⟩ := ‹Nonempty L›
    have hc0 := sig_cube hqh hq π Γ l0 (fun _ _ => true)
    have h1 := hmin _ (K_cov hqh code π Γ l0 _ hc0)
    rw [cost_K hqh hq code Γ l0] at h1
    obtain ⟨l, c, rfl⟩ := (main_lb hqh hq code hcode π Γ X hX).2 h1
    exact ⟨l, _, sig_cube hqh hq π Γ l c, rfl⟩
  · rintro ⟨l, σ, hσ, rfl⟩
    refine ⟨K_cov hqh code π Γ l σ hσ, fun Y hY => ?_⟩
    rw [cost_K hqh hq code Γ l σ]
    exact (main_lb hqh hq code hcode π Γ Y hY).1

end Main

section Transfer

variable {d m n q h : ℕ} {L : Type}

open Classical in
noncomputable def Gr (hqh : q + h = n) (code : L → Finset (Fin d))
    (π : L → Fin m → Equiv.Perm (Fin h)) (Γ : L → Fin m → Equiv.Perm (Fin n)) {N : ℕ}
    (e : Vt d m n h L ≃ Fin N) : Finset (Fin N × Fin N) :=
  univ.filter (fun z => z.1 < z.2 ∧ (Edge hqh code π Γ (e.symm z.1) (e.symm z.2) ∨
    Edge hqh code π Γ (e.symm z.2) (e.symm z.1)))

lemma mem_Gr {hqh : q + h = n} {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)} {N : ℕ}
    {e : Vt d m n h L ≃ Fin N} (z : Fin N × Fin N) :
    z ∈ Gr hqh code π Γ e ↔ z.1 < z.2 ∧ (Edge hqh code π Γ (e.symm z.1) (e.symm z.2) ∨
      Edge hqh code π Γ (e.symm z.2) (e.symm z.1)) := by
  simp [Gr]

lemma edge_ne {hqh : q + h = n} {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)}
    {u v : Vt d m n h L} (he : Edge hqh code π Γ u v) : u ≠ v := by
  cases he with
  | b1 i => simp [bitV]
  | b2 i => simp [bitV]
  | lt l g i => unfold lit; split_ifs <;> simp [gadV, bitV]
  | ab l t j hj => simp [gadV, aV, bV]
  | s1 l t j hj => simp [gadV, portV]
  | s2 l t j => simp [gadV, portV]
  | c1 l t j hj => simp [gadV, portV]
  | c2 l t j hj => simp [gadV, portV]

lemma cov_iff {hqh : q + h = n} {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)} {N : ℕ}
    (e : Vt d m n h L ≃ Fin N) (C : Finset (Fin N)) :
    (∀ z ∈ Gr hqh code π Γ e, z.1 ∈ C ∨ z.2 ∈ C) ↔
      IsCov hqh code π Γ (C.map e.symm.toEmbedding) := by
  constructor
  · intro hC u v huv
    simp only [Finset.mem_map_equiv, Equiv.symm_symm]
    have hne : e u ≠ e v := fun h' => edge_ne huv (e.injective h')
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hC (e u, e v) ((mem_Gr _).2 ⟨hlt, Or.inl (by simpa using huv)⟩)
    · have := hC (e v, e u) ((mem_Gr _).2 ⟨hlt, Or.inr (by simpa using huv)⟩)
      exact this.symm
  · intro hX z hz
    rw [mem_Gr] at hz
    obtain ⟨-, hz | hz⟩ := hz
    · have := hX _ _ hz
      simpa only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply] using this
    · have := hX _ _ hz
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply] at this
      exact this.symm

lemma sum_w (Ω : ℕ) {N : ℕ} (e : Vt d m n h L ≃ Fin N) (C : Finset (Fin N)) :
    C.sum (fun x => wt Ω (e.symm x)) = cost Ω (C.map e.symm.toEmbedding) := by
  unfold cost; rw [Finset.sum_map]; rfl

lemma optN_iff [Fintype L] [DecidableEq L] (hqh : q + h = n) (hq : q ≤ h)
    (code : L → Finset (Fin d)) (hcode : Function.Injective code)
    (π : L → Fin m → Equiv.Perm (Fin h)) (Γ : L → Fin m → Equiv.Perm (Fin n)) [Nonempty L]
    {N : ℕ} (e : Vt d m n h L ≃ Fin N) (C : Finset (Fin N)) :
    ((∀ z ∈ Gr hqh code π Γ e, z.1 ∈ C ∨ z.2 ∈ C) ∧ ∀ E : Finset (Fin N),
      (∀ z ∈ Gr hqh code π Γ e, z.1 ∈ E ∨ z.2 ∈ E) →
        C.sum (fun x => wt (Om L m h) (e.symm x)) ≤ E.sum (fun x => wt (Om L m h) (e.symm x))) ↔
    ∃ l σ, (∀ t, inCubeCoord hqh (π l t) (Γ l t) (σ t)) ∧
      C = (K hqh code Γ l σ).map e.toEmbedding := by
  have hback : ∀ Y : Finset (Vt d m n h L), (Y.map e.toEmbedding).map e.symm.toEmbedding = Y := by
    intro Y; ext v; simp
  have hfwd : ∀ C : Finset (Fin N), (C.map e.symm.toEmbedding).map e.toEmbedding = C := by
    intro C; ext x; simp
  simp only [cov_iff, sum_w]
  constructor
  · rintro ⟨hc, hmin⟩
    obtain ⟨l, σ, hσ, hX⟩ := (opt_iff hqh hq code hcode π Γ (C.map e.symm.toEmbedding)).1
      ⟨hc, fun Y hY => by
        have := hmin (Y.map e.toEmbedding) (by rw [hback]; exact hY)
        rwa [hback] at this⟩
    refine ⟨l, σ, hσ, ?_⟩
    rw [← hX, hfwd]
  · rintro ⟨l, σ, hσ, rfl⟩
    rw [hback]
    have := (opt_iff hqh hq code hcode π Γ (K hqh code Γ l σ)).2 ⟨l, σ, hσ, rfl⟩
    exact ⟨this.1, fun E hE => this.2 _ hE⟩

def isBit0 : Vt d m n h L → Prop
  | Sum.inl (_, k) => k = 0
  | Sum.inr _ => False

lemma bit_of_isBit0 {v : Vt d m n h L} (hv : isBit0 v) : ∃ i, v = bitV i 0 := by
  rcases v with ⟨i, k⟩ | v
  · simp only [isBit0] at hv; exact ⟨i, by simp [bitV, hv]⟩
  · simp [isBit0] at hv

def inSb (q : ℕ) : Vt d m n h L → Bool
  | Sum.inl (_, k) => decide (k = 2)
  | Sum.inr (Sum.inl (_, x, y)) => decide (x.val < q) != decide (y.val < q)
  | Sum.inr (Sum.inr (_, g)) => sideS g

lemma edge_bip {hqh : q + h = n} {code : L → Finset (Fin d)}
    {π : L → Fin m → Equiv.Perm (Fin h)} {Γ : L → Fin m → Equiv.Perm (Fin n)}
    (hΓ : ∀ l t x, x.val < q ↔ (Γ l t x).val < q) {u v : Vt d m n h L}
    (he : Edge hqh code π Γ u v) (hu : ¬ isBit0 u) (hv : ¬ isBit0 v) :
    (inSb q u = true ↔ inSb q v = false) := by
  cases he with
  | b1 i => exact absurd (by simp [isBit0, bitV]) hu
  | b2 i => exact absurd (by simp [isBit0, bitV]) hu
  | lt l g i =>
    unfold lit at hv ⊢
    split_ifs at hv ⊢ with h1 h2
    · exact absurd (by simp [isBit0, bitV]) hv
    · simp [inSb, gadV, bitV, h2]
    · simp [inSb, gadV, bitV, h2]
  | ab l t j hj => simp [inSb, gadV, aV, bV, sideS]
  | s1 l t j hj =>
    have h1 : (topRow hqh j).val < q := hj
    have h2 := (hΓ l t _).1 h1
    simp [inSb, gadV, bV, portV, sideS, h1, h2]
  | s2 l t j =>
    have h1 := not_lt_botRow hqh (π l t j)
    have h2 : ¬ (Γ l t (botRow hqh j)).val < q :=
      fun hc => not_lt_botRow hqh j ((hΓ l t _).2 hc)
    simp [inSb, gadV, bV, portV, sideS, h1, h2]
  | c1 l t j hj =>
    have h1 : (topRow hqh j).val < q := hj
    have h2 : ¬ (Γ l t (botRow hqh j)).val < q :=
      fun hc => not_lt_botRow hqh j ((hΓ l t _).2 hc)
    simp [inSb, gadV, aV, portV, sideS, h1, h2]
  | c2 l t j hj =>
    have h1 := not_lt_botRow hqh (π l t j)
    have h2 : (Γ l t (topRow hqh j)).val < q := (hΓ l t (topRow hqh j)).1 hj
    simp [inSb, gadV, aV, portV, sideS, h1, h2]

end Transfer

section Glue

lemma card_filter_im {β γ : Type} [Fintype β] (s : Finset γ) (P : γ → Prop)
    {iP : DecidablePred P} (Q : β → Prop) [DecidablePred Q] (g : β → γ)
    (hg : Function.Injective g) (hPQ : ∀ Z, (Z ∈ s ∧ P Z) ↔ ∃ l, Q l ∧ g l = Z) :
    (@Finset.filter γ P iP s).card = (univ.filter Q).card := by
  have : @Finset.filter γ P iP s = (univ.filter Q).map ⟨g, hg⟩ := by
    ext Z
    rw [Finset.mem_filter, hPQ, Finset.mem_map]
    simp
  rw [this, Finset.card_map]

lemma stay_eq' {n : ℕ} (q : ℕ) (σ : Equiv.Perm (Fin n))
    (inst : DecidablePred (fun i : Fin n => i.val < q ∧ (σ i).val < q)) :
    (@Finset.filter (Fin n) (fun i => i.val < q ∧ (σ i).val < q) inst univ).card = stay q σ := by
  unfold stay
  have : inst = (fun i => instDecidableAnd) := Subsingleton.elim _ _
  subst this; rfl

lemma card_TopPres {n q h : ℕ} (hqh : q + h = n) :
    Fintype.card {Γ : Equiv.Perm (Fin n) // TopPres q Γ} = q.factorial * h.factorial := by
  rw [Fintype.card_subtype]
  have hP : (univ.filter (fun x : Fin n => x.val < q)).card = q := by
    rw [Fin.card_filter_val_lt]; omega
  have := card_perm_map_iff (univ.filter (fun x : Fin n => x.val < q))
    (univ.filter (fun x : Fin n => x.val < q)) rfl
  rw [hP] at this
  have e : univ.filter (fun Γ : Equiv.Perm (Fin n) => TopPres q Γ) =
      univ.filter (fun π : Equiv.Perm (Fin n) => ∀ j, j ∈ univ.filter (fun x : Fin n => x.val < q) ↔
        π j ∈ univ.filter (fun x : Fin n => x.val < q)) := by
    ext Γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp [TopPres]
  rw [e, this, show n - q = h by omega]

lemma mem_filter' {α : Type} (p : α → Prop) (i : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := by
  letI := i; exact Finset.mem_filter

lemma mem_inter' {α : Type} (i : DecidableEq α) (s t : Finset α) (a : α) :
    (letI := i; a ∈ s ∩ t) ↔ a ∈ s ∧ a ∈ t := by
  letI := i; exact Finset.mem_inter

lemma glue {Λ : Type} [Fintype Λ] {N m n : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : (Fin m × (Fin n × Fin n)) ↪ Fin N) (D : Finset (Fin N))
    (Kn : Λ → (Fin m → Equiv.Perm (Fin n)) → Finset (Fin N)) (codeN : Λ → Finset (Fin N))
    (inC : Λ → (Fin m → Equiv.Perm (Fin n)) → Prop) [∀ l σ, Decidable (inC l σ)]
    (A : ℕ) (lo hi sc : (Fin m → Equiv.Perm (Fin n)) → ℕ)
    (hopt : ∀ C : Finset (Fin N), ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        ∀ E : Finset (Fin N), (∀ e ∈ G, e.1 ∈ E ∨ e.2 ∈ E) → C.sum w ≤ E.sum w) ↔
        ∃ l σ, inC l σ ∧ C = Kn l σ)
    (hne : ∀ l, ∃ σ, inC l σ)
    (htr : ∀ l σ x, (x ∈ Kn l σ ∧ x ∈ D) ↔ x ∈ codeN l)
    (hsub : ∀ l, codeN l ⊆ D)
    (hrd : ∀ l σ t i j, p (t, i, j) ∈ Kn l σ ↔ σ t i = j)
    (hinj : Function.Injective codeN)
    (hcard : Fintype.card Λ = A)
    (hcnt : ∀ σ, lo σ ≤ (univ.filter (fun l => inC l σ)).card * sc σ ∧
      (univ.filter (fun l => inC l σ)).card * sc σ ≤ hi σ) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ E, cov E → C.sum w ≤ E.sum w
    let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm (Fin n)) =>
      ∀ t i j, p (t,i,j) ∈ C ↔ σ t i = j
    let pats := D.powerset.filter (fun Z => ∃ C, opt C ∧ C ∩ D = Z)
    pats.card = A ∧ (∀ C, opt C → ∃ σ, reads C σ) ∧
    ∀ σ : Fin m → Equiv.Perm (Fin n),
      let mu := (Finset.univ.filter (fun C => opt C ∧ reads C σ)).card
      (pats.filter (fun Z => ∃ C, opt C ∧ C ∩ D = Z ∧ reads C σ)).card = mu ∧
        lo σ ≤ mu * sc σ ∧ mu * sc σ ≤ hi σ := by
  try dsimp only
  refine ⟨?_, ?_, fun σ => ?_⟩
  · refine (card_filter_im _ _ (fun _ : Λ => True) codeN hinj ?_).trans ?_
    · intro Z
      rw [Finset.mem_powerset]
      constructor
      · rintro ⟨-, C, hC, hCD⟩
        obtain ⟨l, σ, -, rfl⟩ := (hopt C).1 hC
        refine ⟨l, trivial, ?_⟩
        rw [← hCD]; ext x; rw [mem_inter' _ _ _ x]; exact (htr l σ x).symm
      · rintro ⟨l, -, rfl⟩
        obtain ⟨σ, hσ⟩ := hne l
        refine ⟨hsub l, Kn l σ, (hopt _).2 ⟨l, σ, hσ, rfl⟩, ?_⟩
        ext x; rw [mem_inter' _ _ _ x]; exact htr l σ x
    · simp [hcard]
  · intro C hC
    obtain ⟨l, σ, -, rfl⟩ := (hopt C).1 hC
    exact ⟨σ, hrd l σ⟩
  · have hinj2 : Function.Injective (fun l => Kn l σ) := by
      intro l l' hll
      apply hinj
      ext x
      rw [← htr l σ x, ← htr l' σ x]
      simp only at hll
      rw [hll]
    have hrdeq : ∀ l σ', (∀ t i j, p (t, i, j) ∈ Kn l σ' ↔ σ t i = j) → σ' = σ := by
      intro l σ' hr
      funext t; apply Equiv.ext; intro i
      exact (((hrd l σ' t i (σ' t i)).symm.trans (hr t i (σ' t i))).mp rfl).symm
    have hP2 : ∀ C : Finset (Fin N), (C ∈ (univ : Finset (Finset (Fin N))) ∧
        (((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ E : Finset (Fin N),
          (∀ e ∈ G, e.1 ∈ E ∨ e.2 ∈ E) → C.sum w ≤ E.sum w) ∧
          ∀ t i j, p (t, i, j) ∈ C ↔ σ t i = j)) ↔ ∃ l, inC l σ ∧ Kn l σ = C := by
      intro C
      constructor
      · rintro ⟨-, hC, hr⟩
        obtain ⟨l, σ', hσ', rfl⟩ := (hopt C).1 hC
        obtain rfl := hrdeq l σ' hr
        exact ⟨l, hσ', rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨mem_univ _, (hopt _).2 ⟨l, σ, hl, rfl⟩, hrd l σ⟩
    rw [card_filter_im univ _ (fun l => inC l σ) (fun l => Kn l σ) hinj2 hP2]
    refine ⟨card_filter_im _ _ (fun l => inC l σ) codeN hinj ?_, hcnt σ⟩
    intro Z
    rw [mem_filter' _ _ _ Z, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨-, -⟩, C, hC, hCD, hr⟩
      obtain ⟨l, σ', hσ', rfl⟩ := (hopt C).1 hC
      obtain rfl := hrdeq l σ' hr
      refine ⟨l, hσ', ?_⟩
      rw [← hCD]; ext x; rw [mem_inter' _ _ _ x]; exact (htr l _ x).symm
    · rintro ⟨l, hl, rfl⟩
      refine ⟨⟨hsub l, Kn l σ, (hopt _).2 ⟨l, σ, hl, rfl⟩, ?_⟩, Kn l σ,
        (hopt _).2 ⟨l, σ, hl, rfl⟩, ?_, hrd l σ⟩
      · ext x; rw [mem_inter' _ _ _ x]; exact htr l σ x
      · ext x; rw [mem_inter' _ _ _ x]; exact htr l σ x

end Glue

theorem main_thm : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n m b k d : Nat,
  let V := Fin n
  let q := n/2
  let h := n-q
  let B := h.choose (h/2)
  let W := q.factorial * h.factorial * B
  0 < b → 6 * (b+k) * (m*h+1) ≤ k^2 → (b+k) * W^m ≤ 2^d →
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : (Fin m × (V × V)) ↪ Fin N) (D S : Finset (Fin N)),
    D.card = d ∧ (∀ e ∈ G, e.1 < e.2) ∧ (∀ v, 0 < w v) ∧ (∀ z, p z ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ E, cov E → C.sum w ≤ E.sum w
    let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm V) =>
      ∀ t i j, p (t,i,j) ∈ C ↔ σ t i = j
    let pats := D.powerset.filter (fun Z => ∃ C, opt C ∧ C ∩ D = Z)
    pats.card = (b+k) * W^m ∧ (∀ C, opt C → ∃ σ, reads C σ) ∧
    ∀ σ : Fin m → Equiv.Perm V,
      let mu := (Finset.univ.filter (fun C => opt C ∧ reads C σ)).card
      let scale := Finset.univ.prod (fun t : Fin m => h.choose
        (q - (Finset.univ.filter (fun i : V => i.val < q ∧ (σ t i).val < q)).card))
      (pats.filter (fun Z => ∃ C, opt C ∧ C ∩ D = Z ∧ reads C σ)).card = mu ∧
        b * B^m ≤ mu * scale ∧ mu * scale ≤ (b+2*k) * B^m := by
  intro n m b k d
  dsimp only
  intro hb hk hd
  set q := n / 2 with hqdef
  set h := n - q with hhdef
  have hqh : q + h = n := by omega
  have hq : q ≤ h := by omega
  obtain ⟨f, hf⟩ := good_draw n q h m b k hqh hq hb hk
  have hBpos : 0 < h.choose (h / 2) := Nat.choose_pos (by omega)
  let L := Fin ((b + k) * h.choose (h / 2) ^ m) × (Fin m → {Γ : Equiv.Perm (Fin n) // TopPres q Γ})
  have hTP : Fintype.card {Γ : Equiv.Perm (Fin n) // TopPres q Γ} =
      q.factorial * h.factorial := card_TopPres hqh
  have hLcard : Fintype.card L = (b + k) * (q.factorial * h.factorial * h.choose (h / 2)) ^ m := by
    simp only [L, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, hTP]
    ring
  obtain ⟨code⟩ : Nonempty (L ↪ Finset (Fin d)) :=
    Function.Embedding.nonempty_of_card_le (by rw [hLcard, Fintype.card_finset, Fintype.card_fin]; exact hd)
  haveI hLne : Nonempty L := Fintype.card_pos_iff.mp (by
    rw [hLcard]
    exact Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _)) hBpos) _))
  let πL : L → Fin m → Equiv.Perm (Fin h) := fun l t => f l.1 t
  let ΓL : L → Fin m → Equiv.Perm (Fin n) := fun l t => (l.2 t).1
  have hΓ : ∀ l t x, x.val < q ↔ (ΓL l t x).val < q := fun l t x => (l.2 t).2 x
  let e : Vt d m n h L ≃ Fin (Fintype.card (Vt d m n h L)) := Fintype.equivFin _
  have hΩ : 0 < Om L m h := by unfold Om; omega
  let bitE : Fin d ↪ Fin (Fintype.card (Vt d m n h L)) :=
    ⟨fun i => e (bitV i 0), fun i j hij => by simpa [bitV] using e.injective hij⟩
  let portE : (Fin m × (Fin n × Fin n)) ↪ Fin (Fintype.card (Vt d m n h L)) :=
    ⟨fun z => e (portV z.1 z.2.1 z.2.2), fun z z' hz => by
      have := e.injective hz
      simp only [portV, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
      exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)⟩
  have hbitE : ∀ i, bitE i = e (bitV i 0) := fun i => rfl
  have hportE : ∀ z, portE z = e (portV z.1 z.2.1 z.2.2) := fun z => rfl
  let D : Finset (Fin (Fintype.card (Vt d m n h L))) := univ.map bitE
  let S : Finset (Fin (Fintype.card (Vt d m n h L))) :=
    univ.filter (fun x => inSb q (e.symm x) = true)
  let codeN : L → Finset (Fin (Fintype.card (Vt d m n h L))) := fun l => (code l).map bitE
  let Kn : L → (Fin m → Equiv.Perm (Fin n)) → Finset (Fin (Fintype.card (Vt d m n h L))) :=
    fun l σ => (K hqh code ΓL l σ).map e.toEmbedding
  have hnotD : ∀ x, x ∉ D → ¬ isBit0 (e.symm x) := by
    intro x hx hb0
    obtain ⟨i, hi⟩ := bit_of_isBit0 hb0
    apply hx
    simp only [D, Finset.mem_map, mem_univ, true_and]
    exact ⟨i, by rw [hbitE, ← hi, Equiv.apply_symm_apply]⟩
  refine ⟨Fintype.card (Vt d m n h L), Gr hqh code πL ΓL e, fun x => wt (Om L m h) (e.symm x),
    portE, D, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [D]
  · intro z hz; exact ((mem_Gr z).1 hz).1
  · intro v; exact wt_pos _ hΩ _
  · intro z hz
    simp only [D, Finset.mem_map, mem_univ, true_and] at hz
    obtain ⟨i, hi⟩ := hz
    rw [hbitE, hportE] at hi
    have := e.injective hi
    simp [bitV, portV] at this
  · intro z hz h1 h2
    simp only [S, mem_filter, mem_univ, true_and]
    have hb1 := hnotD _ h1
    have hb2 := hnotD _ h2
    rcases ((mem_Gr z).1 hz).2 with he | he
    · have := edge_bip hΓ he hb1 hb2
      revert this
      generalize inSb q (e.symm z.1) = a
      generalize inSb q (e.symm z.2) = b
      cases a <;> cases b <;> simp
    · have := edge_bip hΓ he hb2 hb1
      revert this
      generalize inSb q (e.symm z.1) = a
      generalize inSb q (e.symm z.2) = b
      cases a <;> cases b <;> simp
  · refine glue (Gr hqh code πL ΓL e) (fun x => wt (Om L m h) (e.symm x)) portE D Kn codeN
      (fun l σ => ∀ t, inCubeCoord hqh (πL l t) (ΓL l t) (σ t)) _ _ _ _
      (fun C => optN_iff hqh hq code code.injective πL ΓL e C)
      (fun l => ⟨sig hqh hq πL ΓL l (fun _ _ => true), sig_cube hqh hq πL ΓL l _⟩)
      ?_ ?_ ?_ ?_ hLcard ?_
    · intro l σ x
      simp only [Kn, Finset.mem_map_equiv, Equiv.symm_symm]
      simp only [D, codeN, Finset.mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨hK, i, rfl⟩
        refine ⟨i, ?_, rfl⟩
        rw [hbitE, Equiv.symm_apply_apply] at hK
        exact (mem_K_bit0 i).1 hK
      · rintro ⟨i, hi, rfl⟩
        refine ⟨?_, i, rfl⟩
        rw [hbitE, Equiv.symm_apply_apply]
        exact (mem_K_bit0 i).2 hi
    · intro l x hx
      simp only [codeN, D, Finset.mem_map] at hx ⊢
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, mem_univ _, rfl⟩
    · intro l σ t i j
      simp only [Kn, Finset.mem_map_equiv, Equiv.symm_symm]
      rw [hportE, Equiv.symm_apply_apply]
      exact mem_K_port t i j
    · intro l l' hll
      apply code.injective
      exact Finset.map_injective bitE hll
    · intro σ
      obtain ⟨hlo, hhi⟩ := hf σ
      rw [← label_count hqh hq f σ] at hlo hhi
      simp only [stay_eq']
      exact ⟨hlo, hhi⟩

end PEqualNP.Outside.L_pcx_547_aux

theorem PEqualNP.Outside.L_pcx_547 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n m b k d : Nat,
  let V := Fin n
  let q := n/2
  let h := n-q
  let B := h.choose (h/2)
  let W := q.factorial * h.factorial * B
  0 < b → 6 * (b+k) * (m*h+1) ≤ k^2 → (b+k) * W^m ≤ 2^d →
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : (Fin m × (V × V)) ↪ Fin N) (D S : Finset (Fin N)),
    D.card = d ∧ (∀ e ∈ G, e.1 < e.2) ∧ (∀ v, 0 < w v) ∧ (∀ z, p z ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let opt := fun (C : Finset (Fin N)) => cov C ∧ ∀ E, cov E → C.sum w ≤ E.sum w
    let reads := fun (C : Finset (Fin N)) (σ : Fin m → Equiv.Perm V) =>
      ∀ t i j, p (t,i,j) ∈ C ↔ σ t i = j
    let pats := D.powerset.filter (fun Z => ∃ C, opt C ∧ C ∩ D = Z)
    pats.card = (b+k) * W^m ∧ (∀ C, opt C → ∃ σ, reads C σ) ∧
    ∀ σ : Fin m → Equiv.Perm V,
      let mu := (Finset.univ.filter (fun C => opt C ∧ reads C σ)).card
      let scale := Finset.univ.prod (fun t : Fin m => h.choose
        (q - (Finset.univ.filter (fun i : V => i.val < q ∧ (σ t i).val < q)).card))
      (pats.filter (fun Z => ∃ C, opt C ∧ C ∩ D = Z ∧ reads C σ)).card = mu ∧
        b * B^m ≤ mu * scale ∧ mu * scale ≤ (b+2*k) * B^m :=
  PEqualNP.Outside.L_pcx_547_aux.main_thm
