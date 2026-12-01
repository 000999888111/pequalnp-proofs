import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5208 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 18, 21, 29, 33, 37, 41, 45, 48, 50, 52, 54, 73, 75, 77, 79, 82, 86, 90, 94, 98, 106, 109, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  dsimp only at h
  have h1 := Finset.ext_iff.mp h ![true, false, false, false, false, false, false]
  have hx := h1.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, (fun p => if p = ![false, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 1 else if p = ![true, true, false, false, false, false, false] then 1 else 0 : (Fin 7 → Bool) → ZMod 2), by decide +kernel, by decide +kernel⟩)
  revert hx
  decide +kernel
