import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61756_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_61756_aux

theorem PEqualNP.Outside.L_meta_61756 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458467 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_61756_aux.ckt, PEqualNP.Outside.L_meta_61756_aux.fan, PEqualNP.Outside.L_meta_61756_aux.rb, by decide, by decide +kernel⟩
