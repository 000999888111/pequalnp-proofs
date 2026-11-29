import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61746_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_61746_aux

theorem PEqualNP.Outside.L_meta_61746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458400 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_61746_aux.ckt, PEqualNP.Outside.L_meta_61746_aux.fan, PEqualNP.Outside.L_meta_61746_aux.rb, by decide, by decide +kernel⟩
