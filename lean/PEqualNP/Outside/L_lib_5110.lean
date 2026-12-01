import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5110

def pt : Fin 7 → Bool := ![true, false, false, false, false, false, false]

def co (p : Fin 7 → Bool) : ZMod 4 := if p = ![false, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 3 else if p = ![true, true, false, false, false, false, false] then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 14, 15, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 60, 61, 66, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 90, 91, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 112, 113, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 4) := by decide +kernel

end PEqualNP.Outside.L_lib_5110

theorem PEqualNP.Outside.L_lib_5110 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 14, 15, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 60, 61, 66, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 90, 91, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 112, 113, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5110.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5110.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5110.co, PEqualNP.Outside.L_lib_5110.one, PEqualNP.Outside.L_lib_5110.coord⟩))
