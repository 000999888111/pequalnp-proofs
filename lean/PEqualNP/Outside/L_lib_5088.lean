import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5088

def pt : Fin 7 → Bool := ![false, false, false, false, false, false, false]

def co (p : Fin 7 → Bool) : ZMod 2 := if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 1 else if p = ![true, true, false, false, false, false, false] then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 2) := by decide +kernel

end PEqualNP.Outside.L_lib_5088

theorem PEqualNP.Outside.L_lib_5088 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5088.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5088.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5088.co, PEqualNP.Outside.L_lib_5088.one, PEqualNP.Outside.L_lib_5088.coord⟩))
