import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65610_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65610_aux

theorem PEqualNP.Outside.L_meta_65610 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361413 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65610_aux.ckt, PEqualNP.Outside.L_meta_65610_aux.fan, PEqualNP.Outside.L_meta_65610_aux.rb, by decide, by decide +kernel⟩
