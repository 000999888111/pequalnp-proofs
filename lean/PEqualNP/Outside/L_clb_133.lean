import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_133_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[⟨.or, [6, 7]⟩,
   ⟨.or, [4, 8]⟩,
   ⟨.or, [4, 5]⟩,
   ⟨.and, [0, 9]⟩,
   ⟨.and, [1, 10]⟩,
   ⟨.or, [11, 12]⟩,
   ⟨.or, [2, 3]⟩,
   ⟨.and, [0, 5]⟩,
   ⟨.and, [1, 8]⟩,
   ⟨.or, [15, 16]⟩,
   ⟨.or, [14, 17]⟩], 13⟩

end PEqualNP.Outside.L_clb_133_aux

open PEqualNP.Outside.L_clb_133_aux PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_clb_133 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (61 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((61 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨circuit, ?_, by decide, by decide, 18, by decide, ?_, ?_⟩
  · simp [Monotone2, circuit]
  · decide +kernel
  · decide +kernel
