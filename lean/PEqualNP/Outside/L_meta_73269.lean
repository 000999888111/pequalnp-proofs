import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73269_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [18, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_73269_aux

theorem PEqualNP.Outside.L_meta_73269 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22695535 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73269_aux.ckt, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_73269_aux.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
