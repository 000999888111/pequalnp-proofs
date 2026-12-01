import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4534

private def pt (m : Nat) : Fin 4 → Bool := fun i => m.testBit i

private def bit4 (v : Bool) : ZMod 4 := if v then 1 else 0

private def InHull4 (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod 4,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit4 (p i)) = bit4 (x i)

private noncomputable def hull4 (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull4 R x) (fun x => Classical.propDecidable (InHull4 R x))
    Finset.univ

private def rel4 : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 14} : Finset Nat) ↔ (0 : Nat) = 1))

private def cfun (p : Fin 4 → Bool) : ZMod 4 :=
  if p = pt 0 then 1 else if p = pt 2 then 3 else if p = pt 3 then 1 else 0

end PEqualNP.Outside.L_lib_4534

open PEqualNP.Outside.L_lib_4534

theorem PEqualNP.Outside.L_lib_4534 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 14} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  change ¬ (rel4 = hull4 rel4)
  intro h
  have hx : pt 1 ∈ hull4 rel4 := by
    simp only [hull4, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨cfun, ?_, ?_⟩
    · decide
    · intro i
      fin_cases i <;> decide
  have hn : pt 1 ∉ rel4 := by
    simp only [rel4, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  rw [← h] at hx
  exact hn hx
