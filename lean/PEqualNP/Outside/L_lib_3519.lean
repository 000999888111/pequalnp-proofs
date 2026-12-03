import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3519 :
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel := by
  intro rel bit InHull hull
  have hr : rel = ∅ := by
    apply Finset.filter_false_of_mem
    intro p _
    simp
  rw [hr]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  have h := (@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 3 ∅ x)) _ _).1 hx
  obtain ⟨c, hc, _⟩ := h.2
  simp at hc
