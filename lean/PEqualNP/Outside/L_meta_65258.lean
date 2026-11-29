import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_65258 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446849 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [15, 20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
