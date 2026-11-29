import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63326_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [18, 19]⟩], 20⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63326_aux

theorem PEqualNP.Outside.L_meta_63326 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830081 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63326_aux.ckt, PEqualNP.Outside.L_meta_63326_aux.fan, PEqualNP.Outside.L_meta_63326_aux.rb, by decide, by decide +kernel⟩
