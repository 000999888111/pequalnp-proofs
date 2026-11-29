import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63580_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [19, 17]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [13, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63580_aux

theorem PEqualNP.Outside.L_meta_63580 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065761 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63580_aux.ckt, PEqualNP.Outside.L_meta_63580_aux.fan, PEqualNP.Outside.L_meta_63580_aux.rb, by decide, by decide +kernel⟩
