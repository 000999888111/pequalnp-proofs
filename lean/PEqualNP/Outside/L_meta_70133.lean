import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70133_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [8, 17]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [15, 20]⟩], 21⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_70133_aux

theorem PEqualNP.Outside.L_meta_70133 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789091 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70133_aux.ckt, PEqualNP.Outside.L_meta_70133_aux.fan, PEqualNP.Outside.L_meta_70133_aux.rb, by decide, by decide +kernel⟩
