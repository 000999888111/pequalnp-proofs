import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66586 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29009636988 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[
    ⟨.or, [8, 11]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [0, 18]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [14, 17]⟩,
    ⟨.or, [1, 19]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [2, 20]⟩,
    ⟨.and, [24, 26]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [21, 28]⟩,
    ⟨.or, [25, 27]⟩,
    ⟨.or, [29, 30]⟩
  ], 31⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide +kernel
