import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57865 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147774 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.or, [5, 7]⟩,
      ⟨.not, [8]⟩,
      ⟨.or, [0, 9]⟩,
      ⟨.and, [1, 3]⟩,
      ⟨.not, [11]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.or, [3, 13]⟩,
      ⟨.or, [2, 14]⟩,
      ⟨.or, [1, 15]⟩,
      ⟨.and, [12, 16]⟩,
      ⟨.and, [10, 17]⟩], 18⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
