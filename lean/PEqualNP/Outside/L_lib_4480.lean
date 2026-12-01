import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4480 :
    ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 4 rel) := by
  intro h
  extract_lets bit InHull hull rel at h
  replace h := h.symm
  have hx : (![true, false, false, false] : Fin 4 → Bool) ∉ rel := by simp only [rel]; decide
  apply hx
  rw [← h]
  simp only [hull, InHull, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p => if p = ![false, false, false, false] then (2 : ZMod 4) else if p = ![false, true, false, false] then (3 : ZMod 4) else if p = ![false, false, true, false] then (3 : ZMod 4) else if p = ![true, true, true, false] then (1 : ZMod 4) else 0, ?_, ?_⟩
  · simp only [rel]; decide
  · simp only [rel, bit]; decide
