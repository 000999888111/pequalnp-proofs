import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57750 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (281235262 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.not, [10]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [6, 12]⟩,
      ⟨.and, [0, 1]⟩,
      ⟨.or, [8, 14]⟩,
      ⟨.or, [7, 15]⟩,
      ⟨.and, [13, 16]⟩], 17⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
