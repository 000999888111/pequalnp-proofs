import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70109_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_70109_aux

theorem PEqualNP.Outside.L_meta_70109 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787872 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70109_aux.ckt, PEqualNP.Outside.L_meta_70109_aux.fan, PEqualNP.Outside.L_meta_70109_aux.rb, by decide, by decide +kernel⟩
