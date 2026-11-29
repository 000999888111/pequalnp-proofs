import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70223 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803873 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 6]⟩,
      ⟨.or, [7, 10]⟩,
      ⟨.or, [1, 2]⟩,
      ⟨.or, [8, 10]⟩,
      ⟨.and, [0, 5]⟩,
      ⟨.and, [11, 12]⟩,
      ⟨.and, [3, 8]⟩,
      ⟨.and, [4, 13]⟩,
      ⟨.or, [14, 15]⟩,
      ⟨.or, [16, 18]⟩,
      ⟨.or, [17, 19]⟩], 20⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj i hi
    have h : j < 11 := hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;>
      rcases hi with rfl | rfl <;> decide
