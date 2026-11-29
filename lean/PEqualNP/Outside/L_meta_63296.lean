import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63296_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [15, 20]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63296_aux

theorem PEqualNP.Outside.L_meta_63296 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14002407 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63296_aux.ckt, PEqualNP.Outside.L_meta_63296_aux.fan, PEqualNP.Outside.L_meta_63296_aux.rb, by decide, by decide +kernel⟩
