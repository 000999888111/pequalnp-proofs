import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64310 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162916 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [13, 12]⟩,
    ⟨.or, [4, 13]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [17, 15]⟩, ⟨.and, [0, 7]⟩,
    ⟨.and, [14, 16]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
