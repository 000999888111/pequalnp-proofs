import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73177_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 20]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [13, 24]⟩, ⟨.or, [11, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_73177_aux

theorem PEqualNP.Outside.L_meta_73177 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661606 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73177_aux.ckt, PEqualNP.Outside.L_meta_73177_aux.fan, PEqualNP.Outside.L_meta_73177_aux.rb, by decide, by decide +kernel⟩
