import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70968 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32419429059 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 18]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 29]⟩], 30⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
