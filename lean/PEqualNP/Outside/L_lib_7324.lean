import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7324_aux

def sg (b : Bool) : ℚ := if b then -1 else 1

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg]

theorem mu_eq (d : Fin 4 → Bool) :
    (if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 0 then (0 : ℚ)
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 1 then (3 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 2 then (2 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 3 then (1 : ℚ) / 32
    else (4 : ℚ) / 32) =
    (1 / 16) * (1 + ∑ o : Fin 4, (-(1 / 4 : ℚ)) * ∏ j : Fin 4, (if j = o then 1 else sg (d j))) := by
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  cases d 0 <;> cases d 1 <;> cases d 2 <;> cases d 3 <;> simp [sg] <;> norm_num

theorem flip_zero {ι : Type} [Fintype ι] {n : ℕ} (P : ι → Prop) [DecidablePred P]
    (g : ι → Fin n) (v : Fin n)
    (h : (Finset.univ.filter (fun p => P p ∧ g p = v)).card % 2 = 1) :
    ∑ x : Fin n → Bool, ∏ p, (if P p then sg (x (g p)) else 1) = 0 := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x v (!x v)
      invFun := fun x => Function.update x v (!x v)
      left_inv := by intro x; ext w; by_cases hw : w = v <;> simp [Function.update, hw]
      right_inv := by intro x; ext w; by_cases hw : w = v <;> simp [Function.update, hw] }
  have key : ∀ x : Fin n → Bool,
      ∏ p, (if P p then sg (e x (g p)) else 1) = - ∏ p, (if P p then sg (x (g p)) else 1) := by
    intro x
    have h1 : ∀ p, (if P p then sg (e x (g p)) else 1) =
        (if P p ∧ g p = v then (-1 : ℚ) else 1) * (if P p then sg (x (g p)) else 1) := by
      intro p
      by_cases hp : P p <;> by_cases hg : g p = v <;>
        simp [hp, hg, e, Function.update, sg]; cases x v <;> simp
    rw [Finset.prod_congr rfl (fun p _ => h1 p), Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hodd : Odd (Finset.univ.filter (fun p => P p ∧ g p = v)).card := Nat.odd_iff.mpr h
    rw [hodd.neg_one_pow]
    ring
  have hs : ∑ x : Fin n → Bool, ∏ p, (if P p then sg (x (g p)) else 1) =
      ∑ x : Fin n → Bool, ∏ p, (if P p then sg (e x (g p)) else 1) :=
    (Equiv.sum_comp e (fun x => ∏ p, (if P p then sg (x (g p)) else 1))).symm
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_neg_distrib] at hs
  linarith


theorem vanish {n m : ℕ} (S : Fin m → Fin 4 → Fin n) (f : Fin m → Fin 4 → Bool)
    (B : Finset (Fin m))
    (hB : ∀ om : Fin m → Fin 4, ∃ v : Fin n,
        (Finset.univ.filter (fun p : Fin m × Fin 4 =>
          p.1 ∈ B ∧ p.2 ≠ om p.1 ∧ S p.1 p.2 = v)).card % 2 = 1) :
    ∑ x : Fin n → Bool, ∏ c ∈ B, ∑ o : Fin 4, (-(1 / 4 : ℚ)) *
      ∏ j : Fin 4, (if j = o then 1 else sg (x (S c j)) * sg (f c j)) = 0 := by
  have h1 : ∀ x : Fin n → Bool, (∏ c ∈ B, ∑ o : Fin 4, (-(1 / 4 : ℚ)) *
      ∏ j : Fin 4, (if j = o then 1 else sg (x (S c j)) * sg (f c j))) =
      ∑ om : Fin m → Fin 4, ∏ c, (if c ∈ B then (-(1 / 4 : ℚ)) *
        ∏ j : Fin 4, (if j = om c then 1 else sg (x (S c j)) * sg (f c j)) else 1 / 4) := by
    intro x
    refine Eq.trans ?_ (Fintype.prod_sum (fun (c : Fin m) (o : Fin 4) =>
      if c ∈ B then (-(1 / 4 : ℚ)) *
        ∏ j : Fin 4, (if j = o then 1 else sg (x (S c j)) * sg (f c j)) else 1 / 4))
    rw [← Finset.prod_subset (Finset.subset_univ B) (fun c _ hc => by
      simp only [hc, ite_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num)]
    refine Finset.prod_congr rfl (fun c hc => ?_)
    simp only [hc, ite_true]
  have h2 : ∀ (om : Fin m → Fin 4) (x : Fin n → Bool),
      ∏ c, (if c ∈ B then (-(1 / 4 : ℚ)) *
        ∏ j : Fin 4, (if j = om c then 1 else sg (x (S c j)) * sg (f c j)) else 1 / 4) =
      (∏ c, (if c ∈ B then (-(1 / 4 : ℚ)) *
        ∏ j : Fin 4, (if j = om c then 1 else sg (f c j)) else 1 / 4)) *
      ∏ p : Fin m × Fin 4, (if (p.1 ∈ B ∧ p.2 ≠ om p.1) then sg (x (S p.1 p.2)) else 1) := by
    intro om x
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    by_cases hc : c ∈ B
    · simp only [hc, ite_true, true_and, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j = om c
      · simp [hj]
      · simp [hj, mul_comm]
    · simp [hc]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun om _ => ?_)
  simp_rw [h2 om]
  rw [← Finset.mul_sum]
  obtain ⟨v, hv⟩ := hB om
  rw [flip_zero (fun p : Fin m × Fin 4 => p.1 ∈ B ∧ p.2 ≠ om p.1) (fun p => S p.1 p.2) v
    (by simpa only [and_assoc] using hv), mul_zero]

end PEqualNP.Outside.L_lib_7324_aux

theorem PEqualNP.Outside.L_lib_7324 : (∀ (n m : ℕ) (S : Fin m → Fin 4 → Fin n),
  let mu : (Fin 4 → Bool) → ℚ := fun d =>
    if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 0 then (0 : ℚ)
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 1 then (3 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 2 then (2 : ℚ) / 32
    else if (Finset.univ.filter (fun j : Fin 4 => d j = true)).card = 3 then (1 : ℚ) / 32
    else (4 : ℚ) / 32
  (∀ (B : Finset (Fin m)), B.Nonempty →
    ∀ (om : Fin m → Fin 4),
      ∃ (v : Fin n),
        (Finset.univ.filter (fun p : Fin m × Fin 4 =>
          p.1 ∈ B ∧ p.2 ≠ om p.1 ∧ S p.1 p.2 = v)).card % 2 = 1) →
  ∀ (f : Fin m → Fin 4 → Bool),
    Finset.univ.sum (fun x : Fin n → Bool =>
      Finset.univ.prod (fun c : Fin m => mu (fun j : Fin 4 => xor (x (S c j)) (f c j)))) =
    (2 : ℚ) ^ n / (16 : ℚ) ^ m) := by
  intro n m S mu hB f
  have hG : ∀ (x : Fin n → Bool) (c : Fin m), mu (fun j => xor (x (S c j)) (f c j)) =
      (1 / 16) * (1 + ∑ o : Fin 4, (-(1 / 4 : ℚ)) *
        ∏ j : Fin 4, (if j = o then 1 else L_lib_7324_aux.sg (x (S c j)) * L_lib_7324_aux.sg (f c j))) := by
    intro x c
    refine (PEqualNP.Outside.L_lib_7324_aux.mu_eq _).trans ?_
    simp only [PEqualNP.Outside.L_lib_7324_aux.sg_xor]
  rw [Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun c _ => hG x c))]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_one_add, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single ∅]
  · simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [div_pow, one_pow]
    ring
  · intro B _ hne
    simpa only [← Finset.mul_sum] using PEqualNP.Outside.L_lib_7324_aux.vanish S f B
      (hB B (Finset.nonempty_iff_ne_empty.mpr hne))
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h
