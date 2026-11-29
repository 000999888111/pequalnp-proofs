import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63588_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [6, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [10, 19]⟩, ⟨.or, [21, 22]⟩], 23⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63588_aux

theorem PEqualNP.Outside.L_meta_63588 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065767 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63588_aux.ckt, PEqualNP.Outside.L_meta_63588_aux.fan, PEqualNP.Outside.L_meta_63588_aux.rb, by decide, by decide +kernel⟩
