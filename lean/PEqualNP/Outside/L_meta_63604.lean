import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63604_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 16]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63604_aux

theorem PEqualNP.Outside.L_meta_63604 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096385 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63604_aux.ckt, PEqualNP.Outside.L_meta_63604_aux.fan, PEqualNP.Outside.L_meta_63604_aux.rb, by decide, by decide +kernel⟩
