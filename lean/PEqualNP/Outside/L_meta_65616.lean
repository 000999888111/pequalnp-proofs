import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65616_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [18, 17]⟩, ⟨.or, [20, 2]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [15, 22]⟩], 23⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65616_aux

theorem PEqualNP.Outside.L_meta_65616 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361442 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65616_aux.ckt, PEqualNP.Outside.L_meta_65616_aux.fan, PEqualNP.Outside.L_meta_65616_aux.rb, by decide, by decide +kernel⟩
