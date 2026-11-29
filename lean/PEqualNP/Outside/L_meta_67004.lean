import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67004 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1162322361 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [19, 0]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [22, 12]⟩, ⟨.and, [21, 24]⟩, ⟨.and, [25, 17]⟩, ⟨.or, [27, 26]⟩], 28⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
