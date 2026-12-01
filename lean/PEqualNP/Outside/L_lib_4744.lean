import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace PEqualNP.Outside.L_lib_4744
private def rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 7, 11, 12, 15, 18, 21, 25, 26, 30, 33, 37, 38, 42, 45, 48, 51, 52, 56, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
private def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
private def InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
private noncomputable def hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

private def pt (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

-- The excluded mask 4 is the affine combination 0 - 3 + 7.
private def coeff (p : Fin 6 → Bool) : ZMod 4 :=
  (if pt 0 = p then 1 else 0) - (if pt 3 = p then 1 else 0) +
  (if pt 7 = p then 1 else 0)

end PEqualNP.Outside.L_lib_4744

open PEqualNP.Outside.L_lib_4744 in
theorem PEqualNP.Outside.L_lib_4744 : ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 7, 11, 12, 15, 18, 21, 25, 26, 30, 33, 37, 38, 42, 45, 48, 51, 52, 56, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 4 rel) := by
  change rel ≠ hull 4 rel
  intro eq
  have h0 : pt 0 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h2 : pt 3 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h3 : pt 7 ∈ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  have h1 : pt 4 ∉ rel := by simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]; decide
  apply h1
  rw [eq]
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
  · simp [coeff, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0, h2, h3]
  · intro i
    simp [coeff, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, h0, h2, h3]
    revert i
    decide
