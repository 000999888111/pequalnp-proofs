import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54457

open PEqualNP.CircuitLowerBounds

private def witnessCircuit : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [0, 4] }
      , { op := GateOp.or, inputs := [1, 10] }
      , { op := GateOp.or, inputs := [1, 5] }
      , { op := GateOp.or, inputs := [2, 6] }
      , { op := GateOp.or, inputs := [11, 12] }
      , { op := GateOp.or, inputs := [12, 8] }
      , { op := GateOp.or, inputs := [13, 7] }
      , { op := GateOp.or, inputs := [16, 3] }
      , { op := GateOp.and, inputs := [14, 17] }
      , { op := GateOp.or, inputs := [15, 9] }
      , { op := GateOp.and, inputs := [10, 19] }
      , { op := GateOp.or, inputs := [20, 18] }
      ]
    output := 21 }

end PEqualNP.Outside.L_meta_54457

theorem PEqualNP.Outside.L_meta_54457 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (799614 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  refine ⟨PEqualNP.Outside.L_meta_54457.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54457.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
