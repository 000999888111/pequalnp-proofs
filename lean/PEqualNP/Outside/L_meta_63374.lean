import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63374_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63374_aux

theorem PEqualNP.Outside.L_meta_63374 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930467 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63374_aux.ckt, PEqualNP.Outside.L_meta_63374_aux.fan, PEqualNP.Outside.L_meta_63374_aux.rb, by decide, by decide +kernel⟩
