import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76013_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [16, 11]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [18, 13]⟩, ⟨.and, [23, 22]⟩, ⟨.or, [24, 7]⟩, ⟨.or, [25, 21]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_76013_aux

theorem PEqualNP.Outside.L_meta_76013 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12651701242 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76013_aux.ckt, PEqualNP.Outside.L_meta_76013_aux.fan, PEqualNP.Outside.L_meta_76013_aux.rb, by decide, by decide +kernel⟩
