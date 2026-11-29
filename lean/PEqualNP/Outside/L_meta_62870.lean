import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62870_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [2, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_62870_aux

theorem PEqualNP.Outside.L_meta_62870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787937 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_62870_aux.ckt, PEqualNP.Outside.L_meta_62870_aux.fan, PEqualNP.Outside.L_meta_62870_aux.rb, by decide, by decide +kernel⟩
