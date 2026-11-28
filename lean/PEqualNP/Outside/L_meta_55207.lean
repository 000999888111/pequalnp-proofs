import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55207 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2199229 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.and, [2, 7]⟩,
      ⟨.and, [6, 8]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.or, [0, 11]⟩,
      ⟨.or, [2, 13]⟩,
      ⟨.not, [14]⟩,
      ⟨.or, [12, 15]⟩], 16⟩
  exact ⟨C, by simp [C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩
