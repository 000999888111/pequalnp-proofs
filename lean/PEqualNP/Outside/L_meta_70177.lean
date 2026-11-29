import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70177 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768962 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
