import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63478_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63478_aux

theorem PEqualNP.Outside.L_meta_63478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16028768 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63478_aux.ckt, PEqualNP.Outside.L_meta_63478_aux.fan, PEqualNP.Outside.L_meta_63478_aux.rb, by decide, by decide +kernel⟩
