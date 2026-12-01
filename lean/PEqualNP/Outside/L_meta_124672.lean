import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124672_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 10]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 18]⟩], 22⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_124672_aux

theorem PEqualNP.Outside.L_meta_124672 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607851 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_124672_aux.ckt, PEqualNP.Outside.L_meta_124672_aux.fan, PEqualNP.Outside.L_meta_124672_aux.rb, by decide, by decide +kernel⟩
