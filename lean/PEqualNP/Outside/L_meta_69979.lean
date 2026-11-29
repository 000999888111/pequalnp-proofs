import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69979_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69979_aux

theorem PEqualNP.Outside.L_meta_69979 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669728 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69979_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_69979_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
