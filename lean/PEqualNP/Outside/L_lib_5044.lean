import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5044 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 17, 22, 24, 30, 32, 33, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 56, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 93, 94, 95, 97, 103, 105, 110, 111, 113, 115, 117, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  dsimp only at h
  have h1 := Finset.ext_iff.mp h ![true, true, false, false, false, false, false]
  have hx := h1.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, (fun p => if p = ![false, false, false, false, false, false, false] then 3 else if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, true, false, false, false, false, false] then 1 else 0 : (Fin 7 → Bool) → ZMod 4), by decide +kernel, by decide +kernel⟩)
  revert hx
  decide +kernel
