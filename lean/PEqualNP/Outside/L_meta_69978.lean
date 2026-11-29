import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69978 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669698 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 12]⟩,
      ⟨.and, [5, 13]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 8]⟩,
      ⟨.or, [11, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj i hi
    have h : j < 10 := hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;>
      rcases hi with rfl | rfl <;> decide
