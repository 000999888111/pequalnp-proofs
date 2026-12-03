import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_131988 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17050852631005690618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨GateOp.and, [0, 2]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.and, [1, 3]⟩,
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.and, [6, 14]⟩,
      ⟨GateOp.or, [8, 12]⟩,
      ⟨GateOp.and, [13, 16]⟩,
      ⟨GateOp.or, [15, 17]⟩], 18⟩
    (by decide +kernel)
