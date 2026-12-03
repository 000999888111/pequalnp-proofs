import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [12, 9]⟩,
    ⟨GateOp.or, [11, 13]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135857_aux

theorem PEqualNP.Outside.L_meta_135857 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (10088063167674511600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135857_aux.witness,
    PEqualNP.Outside.L_meta_135857_aux.h_fan,
    PEqualNP.Outside.L_meta_135857_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
