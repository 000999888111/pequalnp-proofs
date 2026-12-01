import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120066_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [9, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [16, 15]⟩], 17⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_120066_aux

theorem PEqualNP.Outside.L_meta_120066 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332738 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_120066_aux.ckt, PEqualNP.Outside.L_meta_120066_aux.fan, PEqualNP.Outside.L_meta_120066_aux.rb, by decide, by decide +kernel⟩
