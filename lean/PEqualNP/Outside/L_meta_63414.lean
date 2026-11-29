import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63414_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [8, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [16, 7]⟩, ⟨.or, [17, 2]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [13, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63414_aux

theorem PEqualNP.Outside.L_meta_63414 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15965249 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63414_aux.ckt, PEqualNP.Outside.L_meta_63414_aux.fan, PEqualNP.Outside.L_meta_63414_aux.rb, by decide, by decide +kernel⟩
