import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73329_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_73329_aux

theorem PEqualNP.Outside.L_meta_73329 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776879 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73329_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73329_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
