import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70349_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70349_aux

theorem PEqualNP.Outside.L_meta_70349 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15862883 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70349_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_70349_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
