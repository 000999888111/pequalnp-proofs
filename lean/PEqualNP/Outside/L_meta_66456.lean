import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66456_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [6, 20]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [9, 22]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [5, 24]⟩, ⟨.and, [10, 25]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [11, 27]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [26, 30]⟩, ⟨.or, [21, 31]⟩, ⟨.or, [28, 32]⟩], 33⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66456_aux

theorem PEqualNP.Outside.L_meta_66456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57064867254 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66456_aux.ckt, PEqualNP.Outside.L_meta_66456_aux.fan, PEqualNP.Outside.L_meta_66456_aux.rb, by decide, by decide +kernel⟩
