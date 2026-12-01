import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5054

open Finset

def code (p : Fin 7 → Bool) : Nat := ∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0

def cf : (Fin 7 → Bool) → ZMod 3 := fun p =>
  (([2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD (code p) 0 : ZMod 3)

def x0 : Fin 7 → Bool := fun i => Nat.testBit 5 i

theorem witness :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1)), cf p) = 1 ∧
    ∀ i, (∑ p ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1)), cf p * (if p i = true then 1 else 0)) = (if x0 i = true then 1 else 0) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5054

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5054 :
(
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)
) := by
  intro h
  dsimp only at h
  replace h := h.symm
  have key := Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5054.x0
  have hin := (Finset.mem_filter.mp (key.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5054.cf, PEqualNP.Outside.L_lib_5054.witness⟩))).2
  revert hin
  decide +kernel
