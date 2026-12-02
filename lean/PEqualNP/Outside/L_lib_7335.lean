import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat

namespace PEqualNP.Outside.L_lib_7335

private def pairWeight (x : Bool) (a b : Fin 3) : ℚ :=
  if x = true then
    if a = b then 0 else 1 / 6
  else 1 / 9

private def tripleWeight (x y z : Bool) (a b c : Fin 3) : ℚ :=
  if (x = true ∧ a = b) ∨ (y = true ∧ b = c) ∨ (z = true ∧ a = c) then 0
  else
    match x, y, z with
    | false, false, false => 1 / 27
    | true, true, false => if a = c then 1 / 18 else 1 / 9
    | true, false, true => if b = c then 1 / 18 else 1 / 9
    | false, true, true => if a = b then 1 / 18 else 1 / 9
    | true, true, true => 0
    | _, _, _ => 1 / 18

private theorem pairProperties (x : Bool) :
    ∀ a b : Fin 3,
      0 ≤ pairWeight x a b ∧ pairWeight x a b = pairWeight x b a ∧
        (x = true → a = b → pairWeight x a b = 0) := by
  cases x <;> decide +kernel

private theorem pairMarginal (x : Bool) :
    ∀ a : Fin 3, Finset.univ.sum (fun b : Fin 3 => pairWeight x a b) = (1 : ℚ) / 3 := by
  cases x <;> decide +kernel

private theorem tripleProperties (x y z : Bool) :
    ∀ a b c : Fin 3,
      0 ≤ tripleWeight x y z a b c ∧
        tripleWeight x y z a b c = tripleWeight x z y b a c ∧
        tripleWeight x y z a b c = tripleWeight z y x a c b ∧
        (x = true → a = b → tripleWeight x y z a b c = 0) ∧
        (y = true → b = c → tripleWeight x y z a b c = 0) ∧
        (z = true → a = c → tripleWeight x y z a b c = 0) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

private theorem tripleMarginals (x y z : Bool) :
    ¬ (x = true ∧ y = true ∧ z = true) →
    ∀ a b : Fin 3,
      Finset.univ.sum (fun c : Fin 3 => tripleWeight x y z a b c) = pairWeight x a b ∧
        Finset.univ.sum (fun c : Fin 3 => tripleWeight x y z a c b) = pairWeight z a b ∧
        Finset.univ.sum (fun c : Fin 3 => tripleWeight x y z c a b) = pairWeight y a b := by
  cases x <;> cases y <;> cases z <;> decide +kernel

end PEqualNP.Outside.L_lib_7335

open PEqualNP.Outside.L_lib_7335 in

theorem PEqualNP.Outside.L_lib_7335 : ∀ (n : ℕ) (E : Fin n → Fin n → Bool), (∀ u : Fin n, E u u = false) → (∀ u v : Fin n, E u v = E v u) → (∀ u v w : Fin n, ¬ (E u v = true ∧ E v w = true ∧ E u w = true)) → ∃ (w2 : Fin n → Fin n → Fin 3 → Fin 3 → ℚ) (w3 : Fin n → Fin n → Fin n → Fin 3 → Fin 3 → Fin 3 → ℚ), (∀ u v : Fin n, u ≠ v → (∀ a b : Fin 3, 0 ≤ w2 u v a b ∧ w2 u v a b = w2 v u b a ∧ (E u v = true → a = b → w2 u v a b = 0)) ∧ (∀ a : Fin 3, Finset.univ.sum (fun b : Fin 3 => w2 u v a b) = (1 : ℚ) / 3)) ∧ (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → (∀ a b c : Fin 3, 0 ≤ w3 u v w a b c ∧ w3 u v w a b c = w3 v u w b a c ∧ w3 u v w a b c = w3 u w v a c b ∧ (E u v = true → a = b → w3 u v w a b c = 0) ∧ (E v w = true → b = c → w3 u v w a b c = 0) ∧ (E u w = true → a = c → w3 u v w a b c = 0)) ∧ (∀ a b : Fin 3, Finset.univ.sum (fun c : Fin 3 => w3 u v w a b c) = w2 u v a b ∧ Finset.univ.sum (fun c : Fin 3 => w3 u v w a c b) = w2 u w a b ∧ Finset.univ.sum (fun c : Fin 3 => w3 u v w c a b) = w2 v w a b)) := by
  intro n E _ hsym htriangle
  refine ⟨fun u v => pairWeight (E u v),
    fun u v w => tripleWeight (E u v) (E v w) (E u w), ?_, ?_⟩
  · intro u v _
    constructor
    · intro a b
      simpa only [← hsym u v] using pairProperties (E u v) a b
    · exact pairMarginal (E u v)
  · intro u v w _ _ _
    constructor
    · intro a b c
      simpa only [← hsym u v, ← hsym v w] using
        tripleProperties (E u v) (E v w) (E u w) a b c
    · exact tripleMarginals (E u v) (E v w) (E u w) (htriangle u v w)
