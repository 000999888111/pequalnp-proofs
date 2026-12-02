import PEqualNP.MetaComplexity.L115530
import Mathlib

/-!
# L-lib-3470: the edge index `j * (j - 1) / 2 + i` of a pair `i < j` among `n` vertices

Injective, below `n * (n - 1) / 2`, and onto the numbers below `n * (n - 1) / 2`.
Derived from `e_inj`, `e_lt`, `e_surj` of `PEqualNP.MetaComplexity.Star115530`.
-/

open PEqualNP.MetaComplexity.Star115530 in
theorem PEqualNP.Library.L3470 : ∀ (n : ℕ),
  (∀ a b c d : Fin n, (a : ℕ) < (b : ℕ) → (c : ℕ) < (d : ℕ) →
    (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (d : ℕ) * ((d : ℕ) - 1) / 2 + (c : ℕ) → a = c ∧ b = d) ∧
  (∀ a b : Fin n, (a : ℕ) < (b : ℕ) → (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) < n * (n - 1) / 2) ∧
  (∀ e : ℕ, e < n * (n - 1) / 2 → ∃ a b : Fin n, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = e) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d hab hcd h
    obtain ⟨h1, h2⟩ := e_inj hab hcd h
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  · intro a b hab
    exact e_lt hab b.isLt
  · intro e he
    obtain ⟨i, j, hij, hjn, hej⟩ := e_surj n e he
    exact ⟨⟨i, by omega⟩, ⟨j, hjn⟩, hij, hej.symm⟩
