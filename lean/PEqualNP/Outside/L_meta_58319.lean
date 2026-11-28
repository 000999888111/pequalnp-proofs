import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58319 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893741 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 1]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.or, [6, 8]⟩,
      ⟨.not, [9]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.not, [11]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.and, [2, 13]⟩,
      ⟨.or, [12, 14]⟩,
      ⟨.or, [15, 7]⟩,
      ⟨.and, [10, 16]⟩], 17⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
