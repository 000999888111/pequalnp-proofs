import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76017_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [7, 20]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [18, 16]⟩, ⟨.and, [23, 21]⟩, ⟨.or, [2, 22]⟩, ⟨.or, [24, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_76017_aux

theorem PEqualNP.Outside.L_meta_76017 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17660640962 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76017_aux.ckt, PEqualNP.Outside.L_meta_76017_aux.fan, PEqualNP.Outside.L_meta_76017_aux.rb, by decide, by decide +kernel⟩
