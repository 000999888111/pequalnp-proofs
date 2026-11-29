import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62616_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_62616_aux

theorem PEqualNP.Outside.L_meta_62616 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670753 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_62616_aux.ckt, PEqualNP.Outside.L_meta_62616_aux.fan, PEqualNP.Outside.L_meta_62616_aux.rb, by decide, by decide +kernel⟩
