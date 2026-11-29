import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74247 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080871 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [6, 7]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [10, 18]⟩,
    ⟨.and, [4, 16]⟩,
    ⟨.and, [4, 20]⟩,
    ⟨.or, [15, 21]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [22, 23]⟩
  ], 24⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
