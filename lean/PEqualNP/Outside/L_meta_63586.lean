import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63586_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [4, 20]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63586_aux

theorem PEqualNP.Outside.L_meta_63586 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63586_aux.ckt, PEqualNP.Outside.L_meta_63586_aux.fan, PEqualNP.Outside.L_meta_63586_aux.rb, by decide, by decide +kernel⟩
