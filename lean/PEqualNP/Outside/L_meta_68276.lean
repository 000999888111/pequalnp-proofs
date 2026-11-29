import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68276_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [11, 17]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 20]⟩, ⟨.and, [7, 21]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 23]⟩, ⟨.or, [16, 24]⟩, ⟨.or, [19, 25]⟩, ⟨.or, [18, 26]⟩, ⟨.or, [22, 27]⟩], 28⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68276_aux

theorem PEqualNP.Outside.L_meta_68276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54647858352 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68276_aux.ckt, PEqualNP.Outside.L_meta_68276_aux.fan, PEqualNP.Outside.L_meta_68276_aux.rb, by decide, by decide +kernel⟩
