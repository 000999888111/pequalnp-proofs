import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68080_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [15, 23]⟩, ⟨.or, [17, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68080_aux

theorem PEqualNP.Outside.L_meta_68080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44581362048 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68080_aux.ckt, PEqualNP.Outside.L_meta_68080_aux.fan, PEqualNP.Outside.L_meta_68080_aux.rb, by decide, by decide +kernel⟩
