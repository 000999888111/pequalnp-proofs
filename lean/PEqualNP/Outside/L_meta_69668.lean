import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69668_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [20, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [24, 6]⟩], 25⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_69668_aux

theorem PEqualNP.Outside.L_meta_69668 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4047933913 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_69668_aux.ckt, PEqualNP.Outside.L_meta_69668_aux.fan, PEqualNP.Outside.L_meta_69668_aux.rb, by decide, by decide +kernel⟩
