import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73481_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [18, 25]⟩, ⟨.or, [23, 26]⟩], 27⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_73481_aux

theorem PEqualNP.Outside.L_meta_73481 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619303 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73481_aux.ckt, PEqualNP.Outside.L_meta_73481_aux.fan, PEqualNP.Outside.L_meta_73481_aux.rb, by decide, by decide +kernel⟩
