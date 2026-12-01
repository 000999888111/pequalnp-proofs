import PEqualNP.Defs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5074 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 7, 8, 10, 12, 16, 18, 20, 24, 25, 26, 28, 29, 32, 33, 34, 36, 37, 39, 40, 42, 44, 48, 50, 52, 56, 58, 60, 67, 69, 71, 75, 77, 79, 83, 85, 87, 88, 90, 91, 93, 94, 95, 98, 99, 101, 102, 103, 107, 109, 111, 115, 117, 119, 120, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  classical
  dsimp only
  intro eq
  let z : Fin 7 → Bool := fun i => (6 : Nat).testBit i.val
  let code (p : Fin 7 → Bool) : Nat := ∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0
  let c (p : Fin 7 → Bool) : ZMod 4 :=
    if code p = 0 ∨ code p = 7 then 1 else if code p = 1 then 3 else 0
  have membership := Finset.ext_iff.mp eq z
  apply (show ¬ _ from ?_) (membership.mpr ?_)
  · decide +kernel
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ z).mpr
    refine ⟨Finset.mem_univ _, c, ?_, ?_⟩ <;> decide +kernel
