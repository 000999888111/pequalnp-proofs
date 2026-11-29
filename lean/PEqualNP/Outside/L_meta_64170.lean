import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64170_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_64170_aux

theorem PEqualNP.Outside.L_meta_64170 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127937 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_64170_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_64170_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
