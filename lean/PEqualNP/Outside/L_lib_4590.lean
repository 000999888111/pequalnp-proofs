import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4590 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 8, 9, 10, 12, 19, 21, 22, 23, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  have h2 := Finset.ext_iff.mp h (fun i : Fin 5 => decide (i = 0 ∨ i = 1))
  have hr : ¬ ((fun i : Fin 5 => decide (i = 0 ∨ i = 1)) ∈ Finset.univ.filter (fun p : Fin 5 → Bool => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 8, 9, 10, 12, 19, 21, 22, 23, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))) := by
    decide +kernel
  apply hr
  apply h2.mpr
  rw [@Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 ∨ (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 ∨ (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then 1 else 0, ?_, ?_⟩
  · decide +kernel
  · intro i
    revert i
    decide +kernel
