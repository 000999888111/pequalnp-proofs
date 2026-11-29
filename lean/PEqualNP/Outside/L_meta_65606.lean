import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65606_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65606_aux

theorem PEqualNP.Outside.L_meta_65606 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361410 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65606_aux.ckt, PEqualNP.Outside.L_meta_65606_aux.fan, PEqualNP.Outside.L_meta_65606_aux.rb, by decide, by decide +kernel⟩
