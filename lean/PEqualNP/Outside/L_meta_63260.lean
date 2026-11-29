import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63260_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [16, 1]⟩, ⟨.and, [19, 14]⟩, ⟨.or, [18, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63260_aux

theorem PEqualNP.Outside.L_meta_63260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999235 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63260_aux.ckt, PEqualNP.Outside.L_meta_63260_aux.fan, PEqualNP.Outside.L_meta_63260_aux.rb, by decide, by decide +kernel⟩
