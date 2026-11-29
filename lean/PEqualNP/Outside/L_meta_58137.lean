import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58137

private def circ : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨.or, [5, 4]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.or, [1, 2]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.and, [9, 8]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.or, [10, 5]⟩,
      ⟨.and, [6, 11]⟩,
      ⟨.not, [12]⟩,
      ⟨.or, [3, 2]⟩,
      ⟨.and, [15, 14]⟩,
      ⟨.not, [1]⟩,
      ⟨.or, [13, 16]⟩
    ]
    output := 18 }

end PEqualNP.Outside.L_meta_58137

theorem PEqualNP.Outside.L_meta_58137 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376760 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58137.circ, ?_, by decide, by decide⟩
  intro g hg
  simp [PEqualNP.Outside.L_meta_58137.circ] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩
