import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72609_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [6, 18]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 20]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [13, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_72609_aux

theorem PEqualNP.Outside.L_meta_72609 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495821 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_72609_aux.ckt, PEqualNP.Outside.L_meta_72609_aux.fan, PEqualNP.Outside.L_meta_72609_aux.rb, by decide, by decide +kernel⟩
