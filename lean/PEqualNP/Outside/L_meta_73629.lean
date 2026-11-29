import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73629_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [16, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_73629_aux

theorem PEqualNP.Outside.L_meta_73629 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621417 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73629_aux.ckt, PEqualNP.Outside.L_meta_73629_aux.fan, PEqualNP.Outside.L_meta_73629_aux.rb, by decide, by decide +kernel⟩
