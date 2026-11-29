import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_203_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def joint : Circuit :=
  ⟨[⟨.or, [4, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [18, 11]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [20, 5]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [23, 24]⟩,
    ⟨.or, [22, 25]⟩], 17⟩

theorem joint_mono : Monotone2 joint := by simp [Monotone2, joint]

end PEqualNP.Outside.L_clb_203_aux

theorem PEqualNP.Outside.L_clb_203 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4733 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4733 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  refine ⟨PEqualNP.Outside.L_clb_203_aux.joint, PEqualNP.Outside.L_clb_203_aux.joint_mono,
    by decide, by decide, 26, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
