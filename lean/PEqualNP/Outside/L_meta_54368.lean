import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54368

open PEqualNP.CircuitLowerBounds

private def witnessCircuit : Circuit :=
  { gates :=
      [ { op := GateOp.or, inputs := [0, 5] }
      , { op := GateOp.or, inputs := [1, 4] }
      , { op := GateOp.or, inputs := [1, 9] }
      , { op := GateOp.or, inputs := [2, 7] }
      , { op := GateOp.or, inputs := [10, 6] }
      , { op := GateOp.or, inputs := [13, 8] }
      , { op := GateOp.or, inputs := [15, 12] }
      , { op := GateOp.and, inputs := [14, 16] }
      , { op := GateOp.or, inputs := [15, 3] }
      , { op := GateOp.and, inputs := [11, 18] }
      , { op := GateOp.or, inputs := [17, 19] }
      ]
    output := 20 }

end PEqualNP.Outside.L_meta_54368

theorem PEqualNP.Outside.L_meta_54368 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (292792 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  refine ⟨PEqualNP.Outside.L_meta_54368.witnessCircuit, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54368.witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
