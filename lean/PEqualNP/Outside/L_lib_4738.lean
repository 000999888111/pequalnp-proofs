import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4738 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  simp only at h
  have hmem : (![false, true, false, false, true, false] : Fin 6 → Bool) ∈
      (Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 5, 8, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 55, 58, 59, 60, 61, 62, 63} : Finset Nat) ↔ True))) := by
    rw [h]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = ![false, false, false, false, false, false] then 1 else
      if p = ![true, true, false, false, true, false] then 1 else
      if p = ![true, false, false, false, false, false] then 3 else 0, ?_, ?_⟩
    · decide
    · decide
  revert hmem
  decide
