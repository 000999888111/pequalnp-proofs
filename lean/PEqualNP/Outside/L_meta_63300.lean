import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63300_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [14, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [19, 15]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [21, 18]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63300_aux

theorem PEqualNP.Outside.L_meta_63300 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117536 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63300_aux.ckt, PEqualNP.Outside.L_meta_63300_aux.fan, PEqualNP.Outside.L_meta_63300_aux.rb, by decide, by decide +kernel⟩
