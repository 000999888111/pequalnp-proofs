import PEqualNP.MetaComplexity.L115530
import Mathlib

/-!
# L-lib-3471: the edge bits of a vertex set `K`

Bit `e` of the list is set exactly when the pair with edge index `e` has both ends in `K`.
Reading bit `i` gives whether the 2-element set with index `i` lies inside `K`; and when
`K.card = k` the set `K` itself has every one of its pairs set.
-/

open PEqualNP.MetaComplexity.Star115530 in
theorem PEqualNP.Library.L3471 : ∀ (n k : ℕ) (K : Finset (Fin n)),
  (∀ i : ℕ, i < n * (n - 1) / 2 →
    (List.ofFn (fun e : Fin (n * (n - 1) / 2) => decide (∃ a ∈ K, ∃ b ∈ K, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (e : ℕ)))).getD i false =
      decide (∃ Z ∈ Finset.univ.filter (fun W : Finset (Fin n) => W.card = 2 ∧ ∃ a ∈ W, ∃ b ∈ W, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = i), Z ⊆ K)) ∧
  (K.card = k → ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
    (List.ofFn (fun e : Fin (n * (n - 1) / 2) => decide (∃ a ∈ K, ∃ b ∈ K, (a : ℕ) < (b : ℕ) ∧ (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ) = (e : ℕ)))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
 := by
  intro n k K
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [getD_ofFn _ i hi]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨a, ha, b, hb, hab, he⟩
      refine ⟨{a, b}, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.card_pair ?_, a, by simp, b, by simp, hab, he⟩
        intro h
        rw [h] at hab
        exact lt_irrefl _ hab
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact ha
        · rw [hz]; exact hb
    · rintro ⟨Z, hZ, hZK⟩
      rw [Finset.mem_filter] at hZ
      obtain ⟨-, -, a, ha, b, hb, hab, he⟩ := hZ
      exact ⟨a, hZK ha, b, hZK hb, hab, he⟩
  · intro hK
    refine ⟨K, hK, ?_⟩
    intro i hi j hj hij
    rw [getD_ofFn _ _ (e_lt hij j.isLt)]
    exact decide_eq_true ⟨i, hi, j, hj, hij, rfl⟩
