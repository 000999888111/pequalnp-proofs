import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53702

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [11, 17]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_53702

theorem PEqualNP.Outside.L_meta_53702 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (276413 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  refine ⟨PEqualNP.Outside.L_meta_53702.circuit, PEqualNP.Outside.L_meta_53702.monotone, by decide, ?_⟩
  decide +kernel
