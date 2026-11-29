import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73315_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [23, 22]⟩], 24⟩

end PEqualNP.Outside.L_meta_73315_aux

theorem PEqualNP.Outside.L_meta_73315 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776739 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73315_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73315_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
