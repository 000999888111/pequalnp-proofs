import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71840 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497895 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [20, 17]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide
  · decide
  · decide
