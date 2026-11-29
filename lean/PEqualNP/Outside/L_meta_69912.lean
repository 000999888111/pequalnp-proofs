import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69912_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [7, 0]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69912_aux

theorem PEqualNP.Outside.L_meta_69912 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8658147 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69912_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_69912_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
