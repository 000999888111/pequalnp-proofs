import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70408 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998115 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 4]⟩,
      ⟨.or, [0, 10]⟩,
      ⟨.or, [1, 10]⟩,
      ⟨.or, [1, 11]⟩,
      ⟨.or, [3, 4]⟩,
      ⟨.and, [5, 13]⟩,
      ⟨.and, [6, 11]⟩,
      ⟨.and, [7, 12]⟩,
      ⟨.and, [8, 14]⟩,
      ⟨.or, [15, 16]⟩,
      ⟨.or, [17, 19]⟩,
      ⟨.or, [18, 20]⟩], 21⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj i hi
    have h : j < 12 := hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;>
      rcases hi with rfl | rfl <;> decide
