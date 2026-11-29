import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72048 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608871 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [13]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [17, 7]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [22, 21]⟩, ⟨.or, [3, 23]⟩, ⟨.or, [20, 24]⟩, ⟨.and, [19, 25]⟩], 26⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
