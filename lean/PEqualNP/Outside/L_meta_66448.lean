import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66448_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [10, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 18]⟩, ⟨.and, [0, 19]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 25]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [14, 27]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [24, 29]⟩, ⟨.or, [17, 30]⟩], 31⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66448_aux

theorem PEqualNP.Outside.L_meta_66448 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53532452393 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66448_aux.ckt, PEqualNP.Outside.L_meta_66448_aux.fan, PEqualNP.Outside.L_meta_66448_aux.rb, by decide, by decide +kernel⟩
