import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67348_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 18]⟩, ⟨.or, [9, 19]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [3, 24]⟩, ⟨.or, [7, 20]⟩, ⟨.and, [1, 26]⟩, ⟨.or, [23, 27]⟩, ⟨.or, [17, 28]⟩, ⟨.or, [21, 29]⟩, ⟨.or, [25, 30]⟩, ⟨.or, [14, 31]⟩], 32⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_67348_aux

theorem PEqualNP.Outside.L_meta_67348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32159129511 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_67348_aux.ckt, PEqualNP.Outside.L_meta_67348_aux.fan, PEqualNP.Outside.L_meta_67348_aux.rb, by decide, by decide +kernel⟩
