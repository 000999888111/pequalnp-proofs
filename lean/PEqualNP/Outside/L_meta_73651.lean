import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73651_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [17, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 21]⟩], 23⟩

end PEqualNP.Outside.L_meta_73651_aux

theorem PEqualNP.Outside.L_meta_73651 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25841135 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73651_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73651_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
