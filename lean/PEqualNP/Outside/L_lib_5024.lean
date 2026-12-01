import Mathlib

namespace PEqualNP.Outside.L_lib_5024

def point (mask : Nat) (i : Fin 7) : Bool := mask.testBit i.val

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 29, 30, 31, 33, 34, 41, 43, 45, 46, 47, 49, 50, 61, 62, 65, 66, 77, 78, 80, 81, 82, 84, 86, 93, 94, 96, 97, 98, 104, 105, 109, 110, 112, 113, 114, 116, 117, 118, 120, 121, 122, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
def coeff (p : Fin 7 → Bool) : ZMod 3 :=
  if p = point 1 then 1 else
  if p = point 6 then 1 else
  if p = point 7 then 2 else
  0

set_option maxRecDepth 8000 in
theorem pointOutside : point 0 ∉ rel := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem weightsSum : (∑ p ∈ rel, coeff p) = 1 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem coordinates : ∀ i : Fin 7,
    (∑ p ∈ rel, coeff p * (if p i then 1 else 0)) = (if point 0 i then 1 else 0) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5024

theorem PEqualNP.Outside.L_lib_5024 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 29, 30, 31, 33, 34, 41, 43, 45, 46, 47, 49, 50, 61, 62, 65, 66, 77, 78, 80, 81, 82, 84, 86, 93, 94, 96, 97, 98, 104, 105, 109, 110, 112, 113, 114, 116, 117, 118, 120, 121, 122, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro given
  have equals := given.symm
  have outside := PEqualNP.Outside.L_lib_5024.pointOutside
  change _ = PEqualNP.Outside.L_lib_5024.rel at equals
  apply outside
  rw [← equals]
  apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _).mpr
  exact ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5024.coeff, PEqualNP.Outside.L_lib_5024.weightsSum, PEqualNP.Outside.L_lib_5024.coordinates⟩
