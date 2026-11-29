import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64604 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18296033 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [18, 17]⟩, ⟨.or, [1, 19]⟩, ⟨.and, [21, 13]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [23, 22]⟩], 24⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
  · decide
