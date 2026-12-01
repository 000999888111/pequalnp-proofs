import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4696 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 7, 11, 18, 24, 27, 30, 33, 36, 39, 45, 52, 56, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  dsimp only at h
  have h1 := Finset.ext_iff.mp h ![false, false, true, false, false, false]
  have hx := h1.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, (fun p => if p = ![true, false, false, false, false, false] then 1 else if p = ![true, true, false, true, true, false] then 3 else if p = ![false, true, true, true, true, false] then 1 else 0 : (Fin 6 → Bool) → ZMod 4), by decide +kernel, by decide +kernel⟩)
  revert hx
  decide +kernel
