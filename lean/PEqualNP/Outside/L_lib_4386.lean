import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

theorem PEqualNP.Outside.L_lib_4386 : (
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 1 → Bool) → (Fin 1 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 1 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 1 → Bool) → Finset (Fin 1 → Bool) := fun k R =>
    @Finset.filter (Fin 1 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 1 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 1, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
  rel = hull 3 rel) := by
  dsimp only
  let rel : Finset (Fin 1 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 1, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
  have hrel : ∀ x : Fin 1 → Bool, x ∈ rel := by
    intro x
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp⟩
  ext x
  rw [@Finset.mem_filter (Fin 1 → Bool) _ (fun y => Classical.propDecidable _) Finset.univ x]
  constructor
  · intro hx
    refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hx h
    · intro i
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hx h
  · intro _
    exact hrel x
