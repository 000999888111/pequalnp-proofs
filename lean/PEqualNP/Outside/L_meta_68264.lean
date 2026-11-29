import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68264_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [2, 17]⟩, ⟨.and, [7, 18]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [0, 21]⟩, ⟨.and, [10, 22]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [8, 24]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 26]⟩, ⟨.and, [6, 27]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [28, 30]⟩, ⟨.or, [25, 31]⟩, ⟨.or, [14, 32]⟩], 33⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68264_aux

theorem PEqualNP.Outside.L_meta_68264 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20254325681 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68264_aux.ckt, PEqualNP.Outside.L_meta_68264_aux.fan, PEqualNP.Outside.L_meta_68264_aux.rb, by decide, by decide +kernel⟩
