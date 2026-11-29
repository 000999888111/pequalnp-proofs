import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65756_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [10, 18]⟩, ⟨.or, [20, 22]⟩, ⟨.and, [21, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65756_aux

theorem PEqualNP.Outside.L_meta_65756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395172 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65756_aux.ckt, PEqualNP.Outside.L_meta_65756_aux.fan, PEqualNP.Outside.L_meta_65756_aux.rb, by decide, by decide +kernel⟩
