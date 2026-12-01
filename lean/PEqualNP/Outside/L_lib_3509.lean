import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators in
theorem PEqualNP.Outside.L_lib_3509 :
    (let rel : Finset (Fin 1 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 1, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1));
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0;
    let InHull : (k : Nat) → Finset (Fin 1 → Bool) → (Fin 1 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 1 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i);
    let hull : (k : Nat) → Finset (Fin 1 → Bool) → Finset (Fin 1 → Bool) := fun k R =>
      @Finset.filter (Fin 1 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ;
    hull 4 rel = rel) := by
  classical
  dsimp only
  simp only [Finset.notMem_empty, Nat.zero_ne_one, iff_self, Finset.filter_true]
  apply Finset.eq_univ_of_forall
  intro x
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp
  · intro i
    rw [Finset.sum_eq_single x]
    · simp
    · intro p _ h
      simp [h]
    · simp
