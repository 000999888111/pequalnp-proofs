import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66460_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 19]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [1, 21]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 24]⟩, ⟨.and, [7, 25]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [20, 28]⟩, ⟨.or, [14, 29]⟩], 30⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66460_aux

theorem PEqualNP.Outside.L_meta_66460 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36790184501 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66460_aux.ckt, PEqualNP.Outside.L_meta_66460_aux.fan, PEqualNP.Outside.L_meta_66460_aux.rb, by decide, by decide +kernel⟩
