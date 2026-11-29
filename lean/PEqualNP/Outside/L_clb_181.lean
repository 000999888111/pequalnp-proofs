import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_181_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def ckt : Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [13, 21]⟩, ⟨.or, [20, 22]⟩], 15⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_clb_181_aux

theorem PEqualNP.Outside.L_clb_181 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4458 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4458 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_181_aux.ckt, PEqualNP.Outside.L_clb_181_aux.fan, by decide, by decide, 23, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
