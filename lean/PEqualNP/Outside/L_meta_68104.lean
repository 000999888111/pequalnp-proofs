import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68104_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [6, 18]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 20]⟩, ⟨.and, [10, 21]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [11, 23]⟩, ⟨.or, [19, 24]⟩, ⟨.or, [14, 25]⟩, ⟨.or, [22, 26]⟩, ⟨.or, [16, 27]⟩], 28⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68104_aux

theorem PEqualNP.Outside.L_meta_68104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54811325461 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68104_aux.ckt, PEqualNP.Outside.L_meta_68104_aux.fan, PEqualNP.Outside.L_meta_68104_aux.rb, by decide, by decide +kernel⟩
