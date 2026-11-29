import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66484_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [9, 18]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 21]⟩, ⟨.or, [2, 22]⟩, ⟨.and, [6, 23]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 25]⟩, ⟨.or, [20, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [16, 28]⟩, ⟨.or, [19, 29]⟩, ⟨.or, [13, 30]⟩], 31⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66484_aux

theorem PEqualNP.Outside.L_meta_66484 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45033067596 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66484_aux.ckt, PEqualNP.Outside.L_meta_66484_aux.fan, PEqualNP.Outside.L_meta_66484_aux.rb, by decide, by decide +kernel⟩
