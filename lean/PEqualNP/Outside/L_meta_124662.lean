import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_124662 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579179 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [11, 13]⟩,
    ⟨.or, [0, 1]⟩, ⟨.or, [15, 2]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [8, 15]⟩,
    ⟨.or, [18, 19]⟩, ⟨.not, [15]⟩, ⟨.and, [9, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
  · decide
  · decide
