import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65880_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [14, 19]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [15, 20]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [23, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65880_aux

theorem PEqualNP.Outside.L_meta_65880 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20421829 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65880_aux.ckt, PEqualNP.Outside.L_meta_65880_aux.fan, PEqualNP.Outside.L_meta_65880_aux.rb, by decide, by decide +kernel⟩
