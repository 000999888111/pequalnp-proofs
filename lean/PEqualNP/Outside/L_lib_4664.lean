import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4664 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 14, 17, 23, 27, 36, 40, 46, 49, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  dsimp only at h
  have h1 := Finset.ext_iff.mp h ![false, false, false, false, false, false]
  have hx := h1.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, (fun p => if p = ![true, false, false, false, false, false] then 1 else if p = ![true, false, false, false, true, false] then 1 else if p = ![true, true, true, false, true, false] then 1 else if p = ![true, true, false, true, true, false] then 1 else if p = ![true, false, false, false, true, true] then 1 else if p = ![true, false, true, true, true, true] then 1 else if p = ![false, true, true, true, true, true] then 1 else 0 : (Fin 6 → Bool) → ZMod 3), by decide +kernel, by decide +kernel⟩)
  revert hx
  decide +kernel
