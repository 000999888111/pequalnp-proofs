import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65948_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [0, 17]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 20]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [18, 24]⟩], 25⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65948_aux

theorem PEqualNP.Outside.L_meta_65948 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426949 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65948_aux.ckt, PEqualNP.Outside.L_meta_65948_aux.fan, PEqualNP.Outside.L_meta_65948_aux.rb, by decide, by decide +kernel⟩
