import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133930_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133930_aux

theorem PEqualNP.Outside.L_meta_133930 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494787 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133930_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_133930_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
