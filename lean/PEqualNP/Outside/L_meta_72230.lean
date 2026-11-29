import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72230 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658278 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨
    [⟨.or, [9, 7]⟩,
     ⟨.or, [10, 5]⟩,
     ⟨.and, [4, 11]⟩,
     ⟨.not, [9]⟩,
     ⟨.and, [2, 13]⟩,
     ⟨.or, [7, 6]⟩,
     ⟨.and, [0, 15]⟩,
     ⟨.or, [9, 5]⟩,
     ⟨.or, [17, 6]⟩,
     ⟨.and, [3, 18]⟩,
     ⟨.or, [15, 5]⟩,
     ⟨.and, [1, 20]⟩,
     ⟨.or, [16, 12]⟩,
     ⟨.or, [22, 21]⟩,
     ⟨.or, [23, 14]⟩,
     ⟨.or, [24, 19]⟩], 25⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
