import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68324_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [9, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 22]⟩, ⟨.or, [7, 23]⟩, ⟨.and, [21, 24]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [1, 28]⟩, ⟨.or, [16, 27]⟩, ⟨.or, [25, 30]⟩, ⟨.or, [29, 31]⟩, ⟨.or, [20, 32]⟩], 33⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68324_aux

theorem PEqualNP.Outside.L_meta_68324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51488188534 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68324_aux.ckt, PEqualNP.Outside.L_meta_68324_aux.fan, PEqualNP.Outside.L_meta_68324_aux.rb, by decide, by decide +kernel⟩
