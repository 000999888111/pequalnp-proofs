import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76197_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 19]⟩, ⟨.or, [6, 20]⟩, ⟨.or, [9, 21]⟩, ⟨.and, [0, 22]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [9, 24]⟩, ⟨.and, [3, 25]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [23, 27]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [14, 29]⟩], 30⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_76197_aux

theorem PEqualNP.Outside.L_meta_76197 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 653341883 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76197_aux.ckt, PEqualNP.Outside.L_meta_76197_aux.fan, PEqualNP.Outside.L_meta_76197_aux.rb, by decide, by decide +kernel⟩
