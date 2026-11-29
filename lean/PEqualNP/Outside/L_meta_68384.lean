import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68384_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 17]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [10, 19]⟩, ⟨.and, [8, 18]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [1, 23]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [14, 25]⟩, ⟨.or, [16, 26]⟩, ⟨.or, [20, 27]⟩, ⟨.or, [21, 28]⟩], 29⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68384_aux

theorem PEqualNP.Outside.L_meta_68384 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68168649364 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68384_aux.ckt, PEqualNP.Outside.L_meta_68384_aux.fan, PEqualNP.Outside.L_meta_68384_aux.rb, by decide, by decide +kernel⟩
