import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73757 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939437 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [8, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
