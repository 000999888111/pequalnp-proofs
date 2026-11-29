import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65778_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [18, 16]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [22, 23]⟩], 24⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65778_aux

theorem PEqualNP.Outside.L_meta_65778 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395303 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65778_aux.ckt, PEqualNP.Outside.L_meta_65778_aux.fan, PEqualNP.Outside.L_meta_65778_aux.rb, by decide, by decide +kernel⟩
