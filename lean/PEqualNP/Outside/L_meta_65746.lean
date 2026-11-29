import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65746_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65746_aux

theorem PEqualNP.Outside.L_meta_65746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395107 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65746_aux.ckt, PEqualNP.Outside.L_meta_65746_aux.fan, PEqualNP.Outside.L_meta_65746_aux.rb, by decide, by decide +kernel⟩
