import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5012

def pt : Fin 7 → Bool := ![true, true, false, false, false, false, false]

def co (p : Fin 7 → Bool) : ZMod 3 := if p = ![false, false, false, false, false, false, false] then 2 else if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 1 else 0

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 28, 36, 38, 39, 44, 48, 50, 51, 54, 56, 71, 73, 76, 77, 79, 83, 88, 89, 91, 99, 102, 103, 105, 107, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 3) := by decide +kernel

end PEqualNP.Outside.L_lib_5012

theorem PEqualNP.Outside.L_lib_5012 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 28, 36, 38, 39, 44, 48, 50, 51, 54, 56, 71, 73, 76, 77, 79, 83, 88, 89, 91, 99, 102, 103, 105, 107, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5012.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5012.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5012.co, PEqualNP.Outside.L_lib_5012.one, PEqualNP.Outside.L_lib_5012.coord⟩))
