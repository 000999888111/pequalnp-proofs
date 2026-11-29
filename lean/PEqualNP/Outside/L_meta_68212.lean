import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68212_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [8, 18]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 20]⟩, ⟨.and, [7, 21]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [6, 24]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [15, 26]⟩, ⟨.or, [19, 27]⟩, ⟨.or, [22, 28]⟩], 29⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68212_aux

theorem PEqualNP.Outside.L_meta_68212 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68212_aux.ckt, PEqualNP.Outside.L_meta_68212_aux.fan, PEqualNP.Outside.L_meta_68212_aux.rb, by decide, by decide +kernel⟩
