import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [9, 1]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.and, [14, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [15, 16]⟩
  ], 17⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135912_aux

theorem PEqualNP.Outside.L_meta_135912 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (6909752890112648356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135912_aux.witness,
    PEqualNP.Outside.L_meta_135912_aux.h_fan,
    PEqualNP.Outside.L_meta_135912_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
