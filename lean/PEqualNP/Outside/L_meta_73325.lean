import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73325_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 19]⟩, ⟨.or, [5, 20]⟩, ⟨.and, [0, 21]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [18, 24]⟩, ⟨.or, [16, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_73325_aux

theorem PEqualNP.Outside.L_meta_73325 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776783 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73325_aux.ckt, PEqualNP.Outside.L_meta_73325_aux.fan, PEqualNP.Outside.L_meta_73325_aux.rb, by decide, by decide +kernel⟩
