import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76181_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [6, 17]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 23]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 25]⟩, ⟨.and, [2, 26]⟩, ⟨.or, [15, 27]⟩, ⟨.or, [21, 28]⟩, ⟨.or, [22, 29]⟩, ⟨.or, [19, 30]⟩, ⟨.or, [24, 31]⟩], 32⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_76181_aux

theorem PEqualNP.Outside.L_meta_76181 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61875399152 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76181_aux.ckt, PEqualNP.Outside.L_meta_76181_aux.fan, PEqualNP.Outside.L_meta_76181_aux.rb, by decide, by decide +kernel⟩
