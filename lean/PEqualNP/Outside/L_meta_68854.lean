import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68854_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [12, 19]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [14, 22]⟩, ⟨.or, [7, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68854_aux

theorem PEqualNP.Outside.L_meta_68854 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53923849602 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68854_aux.ckt, PEqualNP.Outside.L_meta_68854_aux.fan, PEqualNP.Outside.L_meta_68854_aux.rb, by decide, by decide +kernel⟩
