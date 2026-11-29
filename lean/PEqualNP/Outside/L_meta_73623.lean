import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73623_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 18]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [7, 21]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [12, 23]⟩, ⟨.or, [13, 24]⟩, ⟨.or, [20, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_73623_aux

theorem PEqualNP.Outside.L_meta_73623 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621385 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73623_aux.ckt, PEqualNP.Outside.L_meta_73623_aux.fan, PEqualNP.Outside.L_meta_73623_aux.rb, by decide, by decide +kernel⟩
