import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_205_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [18, 15]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [19, 17]⟩,
    ⟨.and, [13, 20]⟩,
    ⟨.or, [22, 9]⟩], 23⟩

theorem shape : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_clb_205_aux

theorem PEqualNP.Outside.L_clb_205 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4813 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4813 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  exact ⟨PEqualNP.Outside.L_clb_205_aux.circuit, PEqualNP.Outside.L_clb_205_aux.shape, by decide, by decide,
    21, by decide, by decide +kernel, by decide +kernel⟩
