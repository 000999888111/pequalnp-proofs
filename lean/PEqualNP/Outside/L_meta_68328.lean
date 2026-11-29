import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68328_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 17]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [2, 20]⟩, ⟨.and, [8, 21]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [14, 26]⟩], 27⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68328_aux

theorem PEqualNP.Outside.L_meta_68328 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12940497438 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68328_aux.ckt, PEqualNP.Outside.L_meta_68328_aux.fan, PEqualNP.Outside.L_meta_68328_aux.rb, by decide, by decide +kernel⟩
