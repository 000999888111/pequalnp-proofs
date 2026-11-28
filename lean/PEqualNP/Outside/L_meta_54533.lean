import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54533

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 9]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [1, 16]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [19, 18]⟩,
    ⟨.or, [20, 17]⟩], 21⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_54533

theorem PEqualNP.Outside.L_meta_54533 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1867390 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  exact ⟨PEqualNP.Outside.L_meta_54533.circuit, PEqualNP.Outside.L_meta_54533.monotone, by decide +kernel, by decide +kernel⟩
