import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63522_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [20, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63522_aux

theorem PEqualNP.Outside.L_meta_63522 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030850 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63522_aux.ckt, PEqualNP.Outside.L_meta_63522_aux.fan, PEqualNP.Outside.L_meta_63522_aux.rb, by decide, by decide +kernel⟩
