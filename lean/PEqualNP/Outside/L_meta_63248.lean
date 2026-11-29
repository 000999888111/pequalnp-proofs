import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63248_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [7, 16]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_63248_aux

theorem PEqualNP.Outside.L_meta_63248 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999170 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_63248_aux.ckt, PEqualNP.Outside.L_meta_63248_aux.fan, PEqualNP.Outside.L_meta_63248_aux.rb, by decide, by decide +kernel⟩
