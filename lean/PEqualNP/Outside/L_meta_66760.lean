import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66760_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 19]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 21]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [5, 21]⟩, ⟨.or, [2, 24]⟩, ⟨.and, [6, 25]⟩, ⟨.or, [0, 24]⟩, ⟨.and, [8, 27]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [15, 30]⟩, ⟨.or, [26, 31]⟩, ⟨.or, [23, 32]⟩], 33⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66760_aux

theorem PEqualNP.Outside.L_meta_66760 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14106991574 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66760_aux.ckt, PEqualNP.Outside.L_meta_66760_aux.fan, PEqualNP.Outside.L_meta_66760_aux.rb, by decide, by decide +kernel⟩
