import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63452_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [17, 19]⟩], 20⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63452_aux

theorem PEqualNP.Outside.L_meta_63452 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998017 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63452_aux.ckt, PEqualNP.Outside.L_meta_63452_aux.fan, PEqualNP.Outside.L_meta_63452_aux.rb, by decide, by decide +kernel⟩
