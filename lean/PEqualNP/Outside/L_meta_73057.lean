import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73057_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [3, 18]⟩, ⟨.and, [6, 19]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 21]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [15, 23]⟩, ⟨.or, [20, 24]⟩, ⟨.or, [11, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_73057_aux

theorem PEqualNP.Outside.L_meta_73057 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658402 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73057_aux.ckt, PEqualNP.Outside.L_meta_73057_aux.fan, PEqualNP.Outside.L_meta_73057_aux.rb, by decide, by decide +kernel⟩
