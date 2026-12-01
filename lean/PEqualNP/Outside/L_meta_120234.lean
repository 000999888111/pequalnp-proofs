import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120234_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [9, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [14, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_120234_aux

theorem PEqualNP.Outside.L_meta_120234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20428205 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_120234_aux.ckt, PEqualNP.Outside.L_meta_120234_aux.fan, PEqualNP.Outside.L_meta_120234_aux.rb, by decide, by decide +kernel⟩
