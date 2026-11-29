import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_217_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def ckt : Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [3, 22]⟩, ⟨.or, [23, 4]⟩, ⟨.and, [19, 24]⟩], 18⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_clb_217_aux

theorem PEqualNP.Outside.L_clb_217 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (5804 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((5804 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_217_aux.ckt, PEqualNP.Outside.L_clb_217_aux.fan, by decide, by decide, 25, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
