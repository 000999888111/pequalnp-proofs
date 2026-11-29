import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64842_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [20, 19]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_64842_aux

theorem PEqualNP.Outside.L_meta_64842 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328807 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_64842_aux.ckt, PEqualNP.Outside.L_meta_64842_aux.fan, PEqualNP.Outside.L_meta_64842_aux.rb, by decide, by decide +kernel⟩
