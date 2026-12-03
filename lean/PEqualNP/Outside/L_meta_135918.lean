import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.and, [10, 1]⟩,
    ⟨GateOp.and, [9, 6]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [17, 16]⟩
  ], 18⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135918_aux

theorem PEqualNP.Outside.L_meta_135918 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 13 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18374898414817232017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135918_aux.witness,
    PEqualNP.Outside.L_meta_135918_aux.h_fan,
    PEqualNP.Outside.L_meta_135918_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
