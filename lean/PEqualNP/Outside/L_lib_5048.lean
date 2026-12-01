import PEqualNP.Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5048 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 8, 9, 10, 12, 14, 19, 20, 22, 23, 28, 30, 33, 35, 40, 41, 43, 44, 49, 51, 53, 54, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 74, 76, 78, 83, 84, 86, 87, 92, 94, 97, 99, 104, 105, 107, 108, 113, 115, 117, 118, 119, 121, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  dsimp only at h
  have h1 := Finset.ext_iff.mp h ![false, false, false, false, false, false, false]
  have hx := h1.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_univ _, (fun p => if p = ![true, false, false, false, false, false, false] then 1 else if p = ![false, false, false, true, false, false, false] then 1 else if p = ![true, false, false, true, false, false, false] then 2 else 0 : (Fin 7 → Bool) → ZMod 3), by decide +kernel, by decide +kernel⟩)
  revert hx
  decide +kernel
