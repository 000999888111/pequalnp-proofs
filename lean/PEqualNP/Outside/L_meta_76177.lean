import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76177
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 20]⟩, ⟨.and, [21, 12]⟩, ⟨.and, [17, 19]⟩, ⟨.and, [24, 23]⟩, ⟨.and, [22, 15]⟩, ⟨.or, [27, 29]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [28, 31]⟩, ⟨.or, [30, 32]⟩], 33⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_76177

theorem PEqualNP.Outside.L_meta_76177 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50380323915 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76177.witness, PEqualNP.Outside.L_meta_76177.mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
