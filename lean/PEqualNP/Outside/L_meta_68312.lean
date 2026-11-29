import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68312_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 19]⟩, ⟨.and, [9, 20]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [17, 25]⟩, ⟨.or, [23, 26]⟩, ⟨.or, [13, 27]⟩], 28⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68312_aux

theorem PEqualNP.Outside.L_meta_68312 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35576728260 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68312_aux.ckt, PEqualNP.Outside.L_meta_68312_aux.fan, PEqualNP.Outside.L_meta_68312_aux.rb, by decide, by decide +kernel⟩
