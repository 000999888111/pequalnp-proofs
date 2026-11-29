import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_124

theorem main (F : Type) [Field F] (X : Type) [DecidableEq X] (m : ℕ) (A : Fin m → X → F)
    (R : X → X → Finset (Fin m)) (coef : X → X → Fin m → F)
    (hd : ∀ b c c' : X, c ≠ c' → Disjoint (R b c) (R b c'))
    (hs : ∀ b c a : X, ∑ l ∈ R b c, coef b c l * A l a = if a = b then 1 else 0) :
    PEqualNP.RiffleRank.RiffleRankLe m (PEqualNP.RiffleRank.pairId X F) := by
  refine ⟨fun l a b c d => A l a * (if l ∈ R b c then coef b c l else 0)
      * (if l ∈ R b d then 1 else 0),
    fun l => ⟨A l, fun b c => if l ∈ R b c then coef b c l else 0,
      fun b d => if l ∈ R b d then 1 else 0, fun _ _ _ _ => rfl⟩, ?_⟩
  intro a b c d
  simp only [PEqualNP.RiffleRank.pairId]
  by_cases hcd : c = d
  · subst hcd
    have h : ∀ l : Fin m, A l a * (if l ∈ R b c then coef b c l else 0)
        * (if l ∈ R b c then 1 else 0) = if l ∈ R b c then coef b c l * A l a else 0 := by
      intro l
      by_cases h1 : l ∈ R b c
      · simp only [h1, if_true]
        ring
      · simp only [h1, if_false]
        ring
    rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_ite_mem, Finset.univ_inter, hs]
    by_cases hab : a = b <;> simp [hab]
  · have h : ∀ l : Fin m, A l a * (if l ∈ R b c then coef b c l else 0)
        * (if l ∈ R b d then 1 else 0) = 0 := by
      intro l
      by_cases h1 : l ∈ R b c
      · have h2 : l ∉ R b d := Finset.disjoint_left.1 (hd b c d hcd) h1
        simp only [h2, if_false, mul_zero]
      · simp only [h1, if_false, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_const_zero]
    simp [hcd]

end PEqualNP.Outside.L_gct_124

theorem PEqualNP.Outside.L_gct_124 : ∀ (F : Type) [Field F] (X : Type) [DecidableEq X] (m : ℕ) (A : Fin m → X → F) (R : X → X → Finset (Fin m)) (coef : X → X → Fin m → F), (∀ b c c' : X, c ≠ c' → Disjoint (R b c) (R b c')) → (∀ b c a : X, ∑ l ∈ R b c, coef b c l * A l a = if a = b then 1 else 0) → PEqualNP.RiffleRank.RiffleRankLe m (PEqualNP.RiffleRank.pairId X F) :=
  PEqualNP.Outside.L_gct_124.main
