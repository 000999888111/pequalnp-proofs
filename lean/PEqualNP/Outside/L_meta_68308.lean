import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68308_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [8, 19]⟩, ⟨.and, [1, 20]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [9, 23]⟩, ⟨.and, [22, 24]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [21, 26]⟩, ⟨.or, [17, 27]⟩, ⟨.or, [14, 28]⟩, ⟨.or, [25, 29]⟩], 30⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68308_aux

theorem PEqualNP.Outside.L_meta_68308 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68308_aux.ckt, PEqualNP.Outside.L_meta_68308_aux.fan, PEqualNP.Outside.L_meta_68308_aux.rb, by decide, by decide +kernel⟩
