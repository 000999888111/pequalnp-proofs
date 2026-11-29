import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68284_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [11, 22]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 26]⟩, ⟨.or, [11, 27]⟩, ⟨.and, [25, 28]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [29, 30]⟩, ⟨.or, [13, 31]⟩, ⟨.or, [18, 32]⟩], 33⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68284_aux

theorem PEqualNP.Outside.L_meta_68284 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42795171658 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68284_aux.ckt, PEqualNP.Outside.L_meta_68284_aux.fan, PEqualNP.Outside.L_meta_68284_aux.rb, by decide, by decide +kernel⟩
