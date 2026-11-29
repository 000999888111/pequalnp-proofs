import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63246_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [13, 18]⟩, ⟨.and, [12, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63246_aux

theorem PEqualNP.Outside.L_meta_63246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999169 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63246_aux.ckt, PEqualNP.Outside.L_meta_63246_aux.fan, PEqualNP.Outside.L_meta_63246_aux.rb, by decide, by decide +kernel⟩
