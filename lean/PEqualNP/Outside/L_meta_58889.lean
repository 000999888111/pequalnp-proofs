import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58889 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181682 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [5]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.or, [0, 7]⟩,
      ⟨.or, [1, 4]⟩,
      ⟨.and, [0, 9]⟩,
      ⟨.or, [5, 10]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [1, 3]⟩,
      ⟨.or, [2, 4]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.or, [0, 15]⟩,
      ⟨.not, [16]⟩,
      ⟨.and, [12, 17]⟩,
      ⟨.or, [11, 18]⟩,
      ⟨.and, [8, 19]⟩], 20⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
