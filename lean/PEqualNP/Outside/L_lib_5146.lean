import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5146

def pt : Fin 7 → Bool := ![true, false, false, false, false, false, false]

def co (p : Fin 7 → Bool) : ZMod 4 := if p = ![false, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, true, false, false] then 3 else if p = ![true, true, false, false, true, false, false] then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 24, 25, 26, 28, 30, 33, 35, 36, 37, 39, 44, 48, 50, 52, 54, 56, 60, 67, 71, 73, 75, 77, 79, 83, 88, 90, 91, 92, 94, 97, 99, 101, 102, 103, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 4) := by decide +kernel

end PEqualNP.Outside.L_lib_5146

theorem PEqualNP.Outside.L_lib_5146 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 24, 25, 26, 28, 30, 33, 35, 36, 37, 39, 44, 48, 50, 52, 54, 56, 60, 67, 71, 73, 75, 77, 79, 83, 88, 90, 91, 92, 94, 97, 99, 101, 102, 103, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5146.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5146.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5146.co, PEqualNP.Outside.L_lib_5146.one, PEqualNP.Outside.L_lib_5146.coord⟩))
