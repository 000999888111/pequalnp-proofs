import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65752_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [18, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65752_aux

theorem PEqualNP.Outside.L_meta_65752 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395170 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65752_aux.ckt, PEqualNP.Outside.L_meta_65752_aux.fan, PEqualNP.Outside.L_meta_65752_aux.rb, by decide, by decide +kernel⟩
