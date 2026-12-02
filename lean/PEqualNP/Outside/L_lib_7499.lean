import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7499

open Finset

noncomputable def psi : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

theorem psi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 3) :
    psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem psi_mul_sum (b : ZMod 3) :
    ∑ x : ZMod 3, psi (x * b) = if b = 0 then 3 else 0 := by
  rw [AddChar.sum_mulShift (ψ := psi) b (ZMod.isPrimitive_stdAddChar 3)]
  simp

theorem key (x : ZMod 3) :
    ∑ g : ZMod 3, (if g = 0 then (2 : ℂ) else -1) * psi (g * x) = if x ≠ 0 then 3 else 0 := by
  have h1 : ∀ g : ZMod 3, (if g = 0 then (2 : ℂ) else -1) * psi (g * x) =
      (if g = 0 then 3 * psi (g * x) else 0) - psi (g * x) := by
    intro g; split_ifs <;> ring
  simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, psi_mul_sum x]
  by_cases hx : x = 0 <;> simp [hx]

theorem rearr {m n : ℕ} (f : Fin m → Fin n) (γ : Fin m → ZMod 3) (c : Fin n → ZMod 3) :
    ∑ e, γ e * c (f e) = ∑ v, c v * ∑ e ∈ univ.filter (fun e => f e = v), γ e := by
  rw [← sum_fiberwise univ f (fun e => γ e * c (f e))]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [(mem_filter.1 he).2]; ring

theorem inner {m n : ℕ} (src tgt : Fin m → Fin n) (γ : Fin m → ZMod 3) :
    ∑ c : Fin n → ZMod 3, ∏ e, ((if γ e = 0 then (2 : ℂ) else -1) *
        psi (γ e * (c (src e) - c (tgt e)))) =
      (∏ e, (if γ e = 0 then (2 : ℂ) else -1)) *
        (if ∀ v : Fin n, (univ.filter (fun e : Fin m => tgt e = v)).sum γ =
          (univ.filter (fun e : Fin m => src e = v)).sum γ then (3 : ℂ) ^ n else 0) := by
  simp_rw [prod_mul_distrib, ← mul_sum]
  congr 1
  have h2 : ∀ c : Fin n → ZMod 3, ∏ e, psi (γ e * (c (src e) - c (tgt e))) =
      ∏ v, psi (c v * ((univ.filter (fun e : Fin m => src e = v)).sum γ -
        (univ.filter (fun e : Fin m => tgt e = v)).sum γ)) := by
    intro c
    rw [← psi_sum, ← psi_sum]
    congr 1
    have h3 : ∑ e, γ e * (c (src e) - c (tgt e)) =
        ∑ e, γ e * c (src e) - ∑ e, γ e * c (tgt e) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
    rw [h3, rearr src γ c, rearr tgt γ c, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  simp_rw [h2]
  rw [← Fintype.prod_sum (fun v a => psi (a * _))]
  simp_rw [psi_mul_sum, sub_eq_zero]
  rw [Fintype.prod_ite_zero]
  simp only [prod_const, card_univ, Fintype.card_fin]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 fun v => (h1 v).symm) |
    (exfalso; exact h1 fun v => (h2 v).symm)

end PEqualNP.Outside.L_lib_7499

open PEqualNP.Outside.L_lib_7499 in
theorem PEqualNP.Outside.L_lib_7499 : (∀ (n m : ℕ) (src tgt : Fin m → Fin n),
  let colCount : ℕ :=
    (Finset.univ.filter (fun c : Fin n → ZMod 3 => ∀ e : Fin m, c (src e) ≠ c (tgt e))).card
  (3 : ℤ) ^ m * (colCount : ℤ) =
    (3 : ℤ) ^ n *
      (Finset.univ.filter (fun γ : Fin m → ZMod 3 =>
        ∀ v : Fin n,
          (Finset.univ.filter (fun e : Fin m => tgt e = v)).sum γ =
          (Finset.univ.filter (fun e : Fin m => src e = v)).sum γ)).sum
        (fun γ => Finset.univ.prod (fun e : Fin m => if γ e = 0 then (2 : ℤ) else -1))) := by
  intro n m src tgt
  dsimp only
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hL : (3 : ℂ) ^ m * ((Finset.univ.filter (fun c : Fin n → ZMod 3 =>
      ∀ e : Fin m, c (src e) ≠ c (tgt e))).card : ℂ) =
      ∑ c : Fin n → ZMod 3, ∏ e, ∑ g : ZMod 3,
        (if g = 0 then (2 : ℂ) else -1) * psi (g * (c (src e) - c (tgt e))) := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [key, sub_ne_zero]
    rw [Fintype.prod_ite_zero]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> simp
  rw [hL]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  simp_rw [inner src tgt]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs <;> ring
