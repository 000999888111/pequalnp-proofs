import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72260 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658406 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨
    [⟨.or, [8, 6]⟩,
     ⟨.or, [10, 5]⟩,
     ⟨.and, [1, 11]⟩,
     ⟨.or, [7, 6]⟩,
     ⟨.and, [0, 13]⟩,
     ⟨.not, [10]⟩,
     ⟨.and, [4, 15]⟩,
     ⟨.not, [9]⟩,
     ⟨.and, [2, 17]⟩,
     ⟨.or, [6, 5]⟩,
     ⟨.or, [19, 9]⟩,
     ⟨.and, [3, 20]⟩,
     ⟨.or, [16, 12]⟩,
     ⟨.or, [22, 18]⟩,
     ⟨.or, [23, 21]⟩,
     ⟨.or, [24, 14]⟩], 25⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
