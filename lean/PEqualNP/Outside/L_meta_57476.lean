import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57476 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361397 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 5]⟩,
      ⟨.or, [3, 6]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.or, [0, 8]⟩,
      ⟨.not, [3]⟩,
      ⟨.or, [4, 10]⟩,
      ⟨.or, [2, 11]⟩,
      ⟨.or, [0, 2]⟩,
      ⟨.and, [1, 13]⟩,
      ⟨.not, [14]⟩,
      ⟨.and, [12, 15]⟩,
      ⟨.and, [9, 16]⟩], 17⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
