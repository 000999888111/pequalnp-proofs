import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63492_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [20, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63492_aux

theorem PEqualNP.Outside.L_meta_63492 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029795 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63492_aux.ckt, PEqualNP.Outside.L_meta_63492_aux.fan, PEqualNP.Outside.L_meta_63492_aux.rb, by decide, by decide +kernel⟩
