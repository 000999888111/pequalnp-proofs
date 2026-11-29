import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67876_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 17]⟩, ⟨.and, [10, 18]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [5, 21]⟩, ⟨.and, [11, 22]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [8, 24]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [14, 27]⟩, ⟨.or, [19, 28]⟩, ⟨.or, [23, 29]⟩], 30⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_67876_aux

theorem PEqualNP.Outside.L_meta_67876 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58540280224 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_67876_aux.ckt, PEqualNP.Outside.L_meta_67876_aux.fan, PEqualNP.Outside.L_meta_67876_aux.rb, by decide, by decide +kernel⟩
