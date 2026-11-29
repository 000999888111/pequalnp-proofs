import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66444_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [1, 17]⟩, ⟨.and, [6, 18]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [9, 20]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [8, 17]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [14, 24]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [21, 26]⟩], 27⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_66444_aux

theorem PEqualNP.Outside.L_meta_66444 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31223883997 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66444_aux.ckt, PEqualNP.Outside.L_meta_66444_aux.fan, PEqualNP.Outside.L_meta_66444_aux.rb, by decide, by decide +kernel⟩
