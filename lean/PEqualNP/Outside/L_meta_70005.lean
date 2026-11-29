import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70005 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672867 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨
    [⟨.or, [3, 2]⟩,
     ⟨.or, [10, 0]⟩,
     ⟨.and, [11, 6]⟩,
     ⟨.and, [4, 8]⟩,
     ⟨.or, [10, 1]⟩,
     ⟨.and, [14, 7]⟩,
     ⟨.not, [2]⟩,
     ⟨.and, [16, 5]⟩,
     ⟨.or, [17, 12]⟩,
     ⟨.or, [18, 15]⟩,
     ⟨.or, [19, 13]⟩], 20⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
