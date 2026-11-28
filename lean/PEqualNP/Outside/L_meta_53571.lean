import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53571 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (849403 : ℕ).testBit (6 * u.val + v.val)) 10) := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 6]⟩,
      ⟨.or, [7, 1]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.or, [11, 9]⟩,
      ⟨.and, [10, 13]⟩,
      ⟨.or, [14, 5]⟩,
      ⟨.or, [15, 4]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.and, [12, 17]⟩,
      ⟨.or, [16, 18]⟩], 19⟩
  refine ⟨circuit, ?_, ?_, ?_⟩
  · simp [circuit, PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide +kernel
