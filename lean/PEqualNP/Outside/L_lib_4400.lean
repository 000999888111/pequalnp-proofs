import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4400 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  have hE : (Finset.univ.filter (fun p : Fin 3 → Bool => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))) = ∅ := by
    ext p
    simp
  dsimp only
  rw [hE]
  generalize (Finset.univ : Finset (Fin 3 → Bool)) = U
  symm
  have key : ∀ x : Fin 3 → Bool, ¬ ∃ c : (Fin 3 → Bool) → ZMod 4, ∑ p ∈ (∅ : Finset (Fin 3 → Bool)), c p = 1 ∧ ∀ (i : Fin 3), (∑ p ∈ (∅ : Finset (Fin 3 → Bool)), c p * if p i = true then 1 else 0) = if x i = true then 1 else 0 := by
    rintro x ⟨c, h1, _⟩
    rw [Finset.sum_empty] at h1
    have h0 : (0 : ZMod 4) ≠ 1 := by decide
    exact absurd h1 h0
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simp only [Finset.mem_filter] at hx
  exact key x hx.2
