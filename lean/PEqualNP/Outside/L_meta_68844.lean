import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68844_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [6, 17]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 20]⟩, ⟨.and, [11, 21]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [8, 23]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 25]⟩, ⟨.or, [2, 26]⟩, ⟨.or, [3, 27]⟩, ⟨.and, [9, 28]⟩, ⟨.or, [18, 29]⟩, ⟨.or, [22, 30]⟩, ⟨.or, [15, 31]⟩, ⟨.or, [24, 32]⟩, ⟨.or, [19, 33]⟩], 34⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68844_aux

theorem PEqualNP.Outside.L_meta_68844 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33650024220 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68844_aux.ckt, PEqualNP.Outside.L_meta_68844_aux.fan, PEqualNP.Outside.L_meta_68844_aux.rb, by decide, by decide +kernel⟩
