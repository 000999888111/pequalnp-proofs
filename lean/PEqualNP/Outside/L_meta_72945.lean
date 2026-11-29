import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72945_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [11, 22]⟩], 23⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_72945_aux

theorem PEqualNP.Outside.L_meta_72945 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21614053 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_72945_aux.ckt, PEqualNP.Outside.L_meta_72945_aux.fan, PEqualNP.Outside.L_meta_72945_aux.rb, by decide, by decide +kernel⟩
