import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54417

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def matrixCircuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.or, [10, 6]⟩,
     ⟨.or, [11, 9]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.and, [0, 13]⟩,
     ⟨.and, [1, 14]⟩,
     ⟨.and, [2, 12]⟩,
     ⟨.and, [3, 4]⟩,
     ⟨.or, [15, 16]⟩,
     ⟨.or, [19, 17]⟩,
     ⟨.or, [20, 18]⟩], 21⟩

lemma monotone : Monotone2 matrixCircuit := by
  simp [Monotone2, matrixCircuit]

end PEqualNP.Outside.L_meta_54417

theorem PEqualNP.Outside.L_meta_54417 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (292600 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  refine ⟨PEqualNP.Outside.L_meta_54417.matrixCircuit, PEqualNP.Outside.L_meta_54417.monotone, by decide, ?_⟩
  decide +kernel
