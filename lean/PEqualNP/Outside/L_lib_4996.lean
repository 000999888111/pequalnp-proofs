import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4996 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 8, 10, 11, 12, 16, 17, 18, 20, 21, 24, 25, 26, 34, 38, 42, 43, 46, 48, 56, 57, 58, 69, 70, 71, 79, 81, 84, 85, 89, 93, 101, 102, 103, 106, 107, 109, 110, 111, 115, 116, 117, 119, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have hn := (h (fun i => decide (i = 2 ∨ i = 6))).mpr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,
    fun p => if p = (fun _ => false) then 1
      else if p = (fun i => decide (i = 0)) then 3
      else if p = (fun i => decide (i = 0 ∨ i = 2 ∨ i = 6)) then 1 else 0,
    by decide, by decide⟩)
  revert hn
  decide
