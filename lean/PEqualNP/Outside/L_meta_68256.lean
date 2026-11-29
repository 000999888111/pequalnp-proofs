import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68256_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [9, 18]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [11, 20]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 22]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [19, 24]⟩, ⟨.or, [16, 25]⟩], 26⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68256_aux

theorem PEqualNP.Outside.L_meta_68256 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5028854275 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68256_aux.ckt, PEqualNP.Outside.L_meta_68256_aux.fan, PEqualNP.Outside.L_meta_68256_aux.rb, by decide, by decide +kernel⟩
