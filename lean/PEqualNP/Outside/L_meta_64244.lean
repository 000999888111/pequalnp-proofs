import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64244_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_64244_aux

theorem PEqualNP.Outside.L_meta_64244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18159779 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_64244_aux.ckt, PEqualNP.Outside.L_meta_64244_aux.fan, PEqualNP.Outside.L_meta_64244_aux.rb, by decide, by decide +kernel⟩
