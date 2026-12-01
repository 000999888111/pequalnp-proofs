import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4596

def pt : Fin 5 → Bool := ![true, false, false, false, false]

def co (p : Fin 5 → Bool) : ZMod 2 := if p = ![false, false, false, false, false] then 1 else if p = ![false, true, true, false, false] then 1 else if p = ![true, true, true, false, false] then 1 else 0

def rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 9, 12, 13, 14, 17, 18, 19, 22, 26, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 2) := by decide +kernel

end PEqualNP.Outside.L_lib_4596

theorem PEqualNP.Outside.L_lib_4596 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 9, 12, 13, 14, 17, 18, 19, 22, 26, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_4596.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_4596.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4596.co, PEqualNP.Outside.L_lib_4596.one, PEqualNP.Outside.L_lib_4596.coord⟩))
