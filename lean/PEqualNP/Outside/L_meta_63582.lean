import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63582_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 18]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [15, 21]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [22, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63582_aux

theorem PEqualNP.Outside.L_meta_63582 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065763 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63582_aux.ckt, PEqualNP.Outside.L_meta_63582_aux.fan, PEqualNP.Outside.L_meta_63582_aux.rb, by decide, by decide +kernel⟩
