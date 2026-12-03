import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135968_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [5, 3]⟩,
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [9, 0]⟩,
    ⟨GateOp.and, [13, 14]⟩
  ], 15⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135968_aux

theorem PEqualNP.Outside.L_meta_135968 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 10 ∧ C.depth 6 ≤ 5 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (7641107365077101226 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135968_aux.witness,
    PEqualNP.Outside.L_meta_135968_aux.h_fan,
    PEqualNP.Outside.L_meta_135968_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
