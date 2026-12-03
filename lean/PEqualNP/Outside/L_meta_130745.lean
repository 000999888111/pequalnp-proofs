import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130745

def ckt : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [19, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [23, 15]⟩, ⟨.or, [22, 18]⟩, ⟨.and, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_130745

theorem PEqualNP.Outside.L_meta_130745 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2356296615 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130745.ckt, ?_, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_130745.ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
