import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_63276 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999329 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [7, 13]⟩,
    ⟨.or, [3, 4]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [18, 16]⟩], 19⟩,
    ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
