import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73321_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [20, 13]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [24, 23]⟩], 25⟩

end PEqualNP.Outside.L_meta_73321_aux

theorem PEqualNP.Outside.L_meta_73321 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776747 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73321_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73321_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
