import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_133146 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18364832728888446997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.and, [1, 4]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [6, 8]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [3, 10]⟩,
      ⟨GateOp.and, [5, 11]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [2, 13]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.or, [12, 16]⟩,
      ⟨GateOp.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
