import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75188_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [16, 18]⟩, ⟨.not, [19]⟩], 20⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_75188_aux

theorem PEqualNP.Outside.L_meta_75188 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33141991 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_75188_aux.ckt, PEqualNP.Outside.L_meta_75188_aux.fan, PEqualNP.Outside.L_meta_75188_aux.rb, by decide, by decide +kernel⟩
