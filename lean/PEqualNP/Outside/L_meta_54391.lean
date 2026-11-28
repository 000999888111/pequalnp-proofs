import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54391_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.or, [4, 13]⟩,
    ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [9, 16]⟩,
    ⟨GateOp.and, [0, 17]⟩,
    ⟨GateOp.or, [10, 18]⟩,
    ⟨GateOp.or, [15, 19]⟩], 20⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

end PEqualNP.Outside.L_meta_54391_aux

theorem PEqualNP.Outside.L_meta_54391 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (324598 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨PEqualNP.Outside.L_meta_54391_aux.witness, PEqualNP.Outside.L_meta_54391_aux.witness_mono, by decide, ?_⟩
  decide +kernel
