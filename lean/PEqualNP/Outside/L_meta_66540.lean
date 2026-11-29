import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66540_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [6, 18]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 20]⟩, ⟨.or, [4, 21]⟩, ⟨.and, [8, 22]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 20]⟩, ⟨.or, [4, 25]⟩, ⟨.and, [9, 26]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [3, 28]⟩, ⟨.or, [4, 29]⟩, ⟨.and, [10, 30]⟩, ⟨.or, [15, 24]⟩, ⟨.or, [27, 32]⟩, ⟨.or, [31, 33]⟩, ⟨.or, [23, 34]⟩, ⟨.or, [19, 35]⟩], 36⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66540_aux

theorem PEqualNP.Outside.L_meta_66540 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66032420464 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66540_aux.ckt, PEqualNP.Outside.L_meta_66540_aux.fan, PEqualNP.Outside.L_meta_66540_aux.rb, by decide, by decide +kernel⟩
