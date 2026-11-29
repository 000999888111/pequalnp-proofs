import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63444_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [11, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63444_aux

theorem PEqualNP.Outside.L_meta_63444 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15996002 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63444_aux.ckt, PEqualNP.Outside.L_meta_63444_aux.fan, PEqualNP.Outside.L_meta_63444_aux.rb, by decide, by decide +kernel⟩
