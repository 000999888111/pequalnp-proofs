import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72635 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497870 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [19, 18]⟩], 20⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
