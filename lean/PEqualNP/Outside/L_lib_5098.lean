import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5098

def pt : Fin 7 → Bool := ![false, false, false, false, false, false, false]

def co (p : Fin 7 → Bool) : ZMod 4 := if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, false, true, false, false, false, false] then 1 else if p = ![true, false, true, false, false, false, false] then 3 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 5, 6, 10, 11, 14, 17, 20, 21, 25, 26, 27, 29, 30, 33, 34, 36, 37, 38, 42, 43, 46, 49, 52, 53, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 74, 75, 78, 81, 84, 85, 89, 90, 91, 93, 94, 97, 98, 100, 101, 102, 106, 107, 110, 113, 116, 117, 121, 122, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 4) := by decide +kernel

end PEqualNP.Outside.L_lib_5098

theorem PEqualNP.Outside.L_lib_5098 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 5, 6, 10, 11, 14, 17, 20, 21, 25, 26, 27, 29, 30, 33, 34, 36, 37, 38, 42, 43, 46, 49, 52, 53, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 74, 75, 78, 81, 84, 85, 89, 90, 91, 93, 94, 97, 98, 100, 101, 102, 106, 107, 110, 113, 116, 117, 121, 122, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5098.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5098.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5098.co, PEqualNP.Outside.L_lib_5098.one, PEqualNP.Outside.L_lib_5098.coord⟩))
