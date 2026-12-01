import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_4576 :
(¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 10, 21, 25, 26, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have key : ∀ (P : (Fin 5 → Bool) → Prop) (inst : DecidablePred P) (a : Fin 5 → Bool), P a →
      a ∈ @Finset.filter (Fin 5 → Bool) P inst Finset.univ := by
    intro P inst a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
  have hx := (h (![true, true, false, false, false] : Fin 5 → Bool)).2 (key _ _ _ (by
    refine ⟨fun p => (if p = (![false, false, false, false, false] : Fin 5 → Bool) then 3 else 0)
        + (if p = (![true, false, false, false, false] : Fin 5 → Bool) then 1 else 0)
        + (if p = (![false, true, false, false, false] : Fin 5 → Bool) then 1 else 0), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      decide
    · intro i
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
        Finset.mem_univ, true_and]
      revert i
      decide))
  rw [Finset.mem_filter] at hx
  exact absurd hx.2 (by decide)
