import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63174_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [17, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63174_aux

theorem PEqualNP.Outside.L_meta_63174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950561 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63174_aux.ckt, PEqualNP.Outside.L_meta_63174_aux.fan, PEqualNP.Outside.L_meta_63174_aux.rb, by decide, by decide +kernel⟩
