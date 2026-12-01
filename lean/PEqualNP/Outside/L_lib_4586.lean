import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4586

def pt : Fin 5 → Bool := ![true, true, false, false, false]

def co (p : Fin 5 → Bool) : ZMod 3 := if p = ![false, false, false, false, false] then 2 else if p = ![true, false, false, false, false] then 1 else if p = ![false, true, false, false, false] then 1 else 0

def rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 10, 14, 17, 21, 25, 26, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem out : pt ∉ rel := by decide +kernel

set_option maxRecDepth 100000 in
theorem one : (∑ p ∈ rel, co p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coord : ∀ i, (∑ p ∈ rel, co p * (if p i then 1 else 0)) = (if pt i then 1 else 0 : ZMod 3) := by decide +kernel

end PEqualNP.Outside.L_lib_4586

theorem PEqualNP.Outside.L_lib_4586 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 10, 14, 17, 21, 25, 26, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_4586.out ((Finset.ext_iff.mp h PEqualNP.Outside.L_lib_4586.pt).mpr
    ((@Finset.mem_filter _ _ (_) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4586.co, PEqualNP.Outside.L_lib_4586.one, PEqualNP.Outside.L_lib_4586.coord⟩))
