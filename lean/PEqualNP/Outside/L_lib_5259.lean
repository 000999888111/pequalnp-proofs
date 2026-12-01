import PEqualNP.Defs

open scoped BigOperators

theorem PEqualNP.Outside.L_lib_5259 : let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
  rel = hull 4 rel := by
  classical
  dsimp only
  simp only [Finset.notMem_empty, Nat.zero_ne_one, iff_self, Finset.filter_true_of_mem (fun _ _ => trivial)]
  ext x
  simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp
  · intro i
    simp only [ite_mul, one_mul, zero_mul]
    simp
