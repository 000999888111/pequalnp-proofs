import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71896 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560300 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩,
    ⟨.and, [12, 14]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [18, 17]⟩], 19⟩,
    ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
