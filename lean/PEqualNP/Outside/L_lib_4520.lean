import Mathlib


theorem PEqualNP.Outside.L_lib_4520 :
    ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 13, 14} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 3 rel) := by
  intro h
  dsimp only at h
  replace h := h.symm
  have hx := congrArg (fun s => (![true, false, false, false] : Fin 4 → Bool) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hx
  exact absurd (hx.mp ⟨fun p => if p = ![false, false, false, false] then (1 : ZMod 3) else if p = ![false, false, true, false] then (2 : ZMod 3) else if p = ![true, false, true, false] then (1 : ZMod 3) else 0, by decide +kernel⟩) (by decide +kernel)
