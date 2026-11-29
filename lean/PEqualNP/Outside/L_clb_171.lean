import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_171

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def pairCircuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 5]⟩,
    ⟨.and, [14, 15]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 6]⟩,
    ⟨.or, [17, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

lemma legal : Monotone2 pairCircuit := by
  intro gate hg
  simp only [pairCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_clb_171

open PEqualNP.Outside.L_clb_171 in
theorem PEqualNP.Outside.L_clb_171 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 13 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (891 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((891 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  exact ⟨pairCircuit, legal, by decide, by decide, 13, by decide,
    by decide +kernel, by decide +kernel⟩
