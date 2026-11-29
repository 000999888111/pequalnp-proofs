import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65850_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [20, 23]⟩, ⟨.and, [17, 24]⟩], 25⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65850_aux

theorem PEqualNP.Outside.L_meta_65850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20420771 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65850_aux.ckt, PEqualNP.Outside.L_meta_65850_aux.fan, PEqualNP.Outside.L_meta_65850_aux.rb, by decide, by decide +kernel⟩
