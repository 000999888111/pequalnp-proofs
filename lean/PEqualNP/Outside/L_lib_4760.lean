import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4760

def pt : Fin 6 → Bool := ![false, false, false, false, false, false]

def co (p : Fin 6 → Bool) : ZMod 3 := if p = ![true, false, false, false, false, false] then 1 else if p = ![false, false, true, false, true, false] then 1 else if p = ![true, false, true, false, true, false] then 2 else 0

def rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 12, 15, 17, 19, 20, 21, 22, 23, 28, 30, 33, 35, 40, 41, 42, 43, 44, 46, 48, 51, 52, 54, 56, 58, 60, 62} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 3) := by decide +kernel

end PEqualNP.Outside.L_lib_4760

theorem PEqualNP.Outside.L_lib_4760 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 12, 15, 17, 19, 20, 21, 22, 23, 28, 30, 33, 35, 40, 41, 42, 43, 44, 46, 48, 51, 52, 54, 56, 58, 60, 62} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_4760.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_4760.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4760.co, PEqualNP.Outside.L_lib_4760.one, PEqualNP.Outside.L_lib_4760.coord⟩))
