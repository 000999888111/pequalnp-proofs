import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65332_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 20]⟩], 22⟩

end PEqualNP.Outside.L_meta_65332_aux

theorem PEqualNP.Outside.L_meta_65332 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448291 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65332_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_65332_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
