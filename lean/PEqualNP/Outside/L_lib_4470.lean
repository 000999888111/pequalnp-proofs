import PEqualNP.Defs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_4470 : (¬ (
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 4 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
    @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 4 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 6, 9, 10, 12, 14} : Finset Nat) ↔ (1 : Nat) = 1))
  rel = hull 2 rel)) := by
  classical
  dsimp only
  intro eq
  let z : Fin 4 → Bool := fun i => (7 : Nat).testBit i.val
  let code (p : Fin 4 → Bool) : Nat := ∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0
  let c (p : Fin 4 → Bool) : ZMod 2 :=
    if code p = 1 ∨ code p = 3 ∨ code p = 5 then 1 else 0
  have membership := Finset.ext_iff.mp eq z
  apply (show ¬ _ from ?_) (membership.mpr ?_)
  · decide +kernel
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ z).mpr
    refine ⟨Finset.mem_univ _, c, ?_, ?_⟩ <;> decide +kernel
