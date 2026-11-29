import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66536_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 21]⟩, ⟨.and, [3, 22]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [23, 26]⟩, ⟨.or, [14, 27]⟩, ⟨.or, [17, 28]⟩, ⟨.or, [24, 29]⟩, ⟨.or, [20, 30]⟩], 31⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66536_aux

theorem PEqualNP.Outside.L_meta_66536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15747024122 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66536_aux.ckt, PEqualNP.Outside.L_meta_66536_aux.fan, PEqualNP.Outside.L_meta_66536_aux.rb, by decide, by decide +kernel⟩
