import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_194_aux

open Finset

def toFun4 : Fin 5 × Fin 5 × Fin 5 × Fin 5 ≃ (Fin 4 → Fin 5) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun z := (z 0, z 1, z 2, z 3)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl

theorem emb_sum (z : Fin 4 → Fin 5 → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, ∏ j, z j (f j)) = ∑ a, ∑ b, ∑ c, ∑ d,
      if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0 else
        z 0 a * z 1 b * z 2 c * z 3 d := by
  classical
  let u (w : Fin 4 → Fin 5) : ℂ := ∏ j, z j (w j)
  have A : (∑ f : Fin 4 ↪ Fin 5, ∏ j, z j (f j)) =
      ∑ w : Fin 4 → Fin 5, if Function.Injective w then u w else 0 := by
    let E := Equiv.subtypeInjectiveEquivEmbedding (Fin 4) (Fin 5)
    change (∑ e : Fin 4 ↪ Fin 5, u e) = _
    rw [← E.sum_comp (fun e : Fin 4 ↪ Fin 5 => u e), ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) u).symm
  rw [A, ← toFun4.sum_comp (fun w => if Function.Injective w then u w else 0)]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  let w := toFun4 (a, b, c, d)
  have p : w 0 = a := rfl
  have q : w 1 = b := rfl
  have s : w 2 = c := rfl
  have t : w 3 = d := rfl
  have f : Function.Injective w ↔ ¬(a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) := by
    constructor
    · intro o
      have h (i j : Fin 4) (g : i ≠ j) : w i ≠ w j := fun h => g (o h)
      exact not_or_intro (h 0 1 (by decide)) (not_or_intro (h 0 2 (by decide))
        (not_or_intro (h 0 3 (by decide)) (not_or_intro (h 1 2 (by decide))
          (not_or_intro (h 1 3 (by decide)) (h 2 3 (by decide))))))
    · intro g i j v
      simp only [not_or] at g
      fin_cases i <;> fin_cases j <;> first | rfl | grind
  change (if Function.Injective w then u w else 0) = _
  by_cases g : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
  · have k : ¬Function.Injective w := fun h => f.mp h g
    rw [ite_eq_right k, ite_eq_left g]
  · rw [ite_eq_left (f.mpr g), ite_eq_right g]
    change (∏ j, z j (w j)) = _
    simp [Fin.prod_univ_succ, p, q, s, t, mul_assoc]

end PEqualNP.Outside.L_gct_194_aux

open PEqualNP.Outside.L_gct_194_aux in
theorem PEqualNP.Outside.L_gct_194 : ∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120 := by
  intro c d
  let z : Fin 4 → Fin 5 → ℂ := fun j k => 1 + (if k.val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = k.val then (1 : ℂ) else if j.val = (k.val + 1) % 4 then Complex.I else if j.val = (k.val + 2) % 4 then -Complex.I else -1))
  let z' : Fin 4 → Fin 5 → ℂ :=
    ![![1 + c, 1 - c, 1 - c * Complex.I, 1 + c * Complex.I, 1 + d],
      ![1 + c * Complex.I, 1 + c, 1 - c, 1 - c * Complex.I, 1 - d],
      ![1 - c * Complex.I, 1 + c * Complex.I, 1 + c, 1 - c, 1],
      ![1 - c, 1 - c * Complex.I, 1 + c * Complex.I, 1 + c, 1]]
  have hz : z = z' := by
    funext j k
    fin_cases j <;> fin_cases k <;> simp [z, z'] <;> ring
  change (∑ f : Fin 4 ↪ Fin 5, ∏ j, z j (f j)) = 120
  rw [hz, emb_sum]
  simp only [Fin.sum_univ_five]
  simp [z']
  linear_combination (2 * c ^ 4 * Complex.I ^ 2 - 8 * c ^ 4 * Complex.I + 2 * c ^ 4 + 24 * c ^ 2) * Complex.I_sq
