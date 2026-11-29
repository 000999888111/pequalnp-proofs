import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63562_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [17, 16]⟩], 18⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63562_aux

theorem PEqualNP.Outside.L_meta_63562 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032992 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63562_aux.ckt, PEqualNP.Outside.L_meta_63562_aux.fan, PEqualNP.Outside.L_meta_63562_aux.rb, by decide, by decide +kernel⟩
