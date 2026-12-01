import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5164

def pt : Fin 7 → Bool := ![true, false, false, false, false, false, false]

def co (p : Fin 7 → Bool) : ZMod 4 := if p = ![false, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 3 else if p = ![true, true, false, false, false, false, false] then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 13, 17, 21, 25, 29, 33, 34, 35, 37, 38, 39, 42, 43, 46, 47, 49, 51, 53, 55, 58, 62, 65, 69, 72, 74, 76, 78, 80, 81, 84, 85, 88, 89, 90, 92, 93, 94, 98, 102, 106, 110, 114, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 4) := by decide +kernel

end PEqualNP.Outside.L_lib_5164

theorem PEqualNP.Outside.L_lib_5164 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 13, 17, 21, 25, 29, 33, 34, 35, 37, 38, 39, 42, 43, 46, 47, 49, 51, 53, 55, 58, 62, 65, 69, 72, 74, 76, 78, 80, 81, 84, 85, 88, 89, 90, 92, 93, 94, 98, 102, 106, 110, 114, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5164.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5164.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5164.co, PEqualNP.Outside.L_lib_5164.one, PEqualNP.Outside.L_lib_5164.coord⟩))
