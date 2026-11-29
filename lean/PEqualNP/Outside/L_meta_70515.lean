import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70515 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166119 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 6]⟩,
      ⟨.or, [9, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj i hi
    have h : j < 8 := hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;>
      rcases hi with rfl | rfl <;> decide
