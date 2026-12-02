import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_130725 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) C)) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
