import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4766 :
  (
  ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 24, 25, 26, 28, 29, 30, 33, 34, 35, 37, 38, 39, 42, 46, 48, 50, 52, 54, 58, 62} : Finset Nat) ↔ (0 : Nat) = 1))
  rel = hull 3 rel)
  ) := by
  intro h
  have hx := Finset.ext_iff.mp h ![true, false, false, false, false, false]
  refine absurd (hx.mpr ?_) (by decide +kernel)
  refine (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (1 : ZMod 3) else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (2 : ZMod 3) else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then (1 : ZMod 3) else 0, ?_⟩
  decide +kernel
