import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63084_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [20, 18]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63084_aux

theorem PEqualNP.Outside.L_meta_63084 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803812 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63084_aux.ckt, PEqualNP.Outside.L_meta_63084_aux.fan, PEqualNP.Outside.L_meta_63084_aux.rb, by decide, by decide +kernel⟩
