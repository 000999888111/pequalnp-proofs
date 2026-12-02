import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130787

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [20, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 22]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_130787

theorem PEqualNP.Outside.L_meta_130787 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130787.ckt, ?_, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_130787.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
