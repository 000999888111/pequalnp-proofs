import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70453_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [5, 17]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_70453_aux

theorem PEqualNP.Outside.L_meta_70453 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031970 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70453_aux.ckt, PEqualNP.Outside.L_meta_70453_aux.fan, PEqualNP.Outside.L_meta_70453_aux.rb, by decide, by decide +kernel⟩
