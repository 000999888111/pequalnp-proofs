import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135871_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [7, 6]⟩,
    ⟨GateOp.and, [11, 4]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.and, [13, 10]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135871_aux

theorem PEqualNP.Outside.L_meta_135871 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446199892762169616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135871_aux.witness,
    PEqualNP.Outside.L_meta_135871_aux.h_fan,
    PEqualNP.Outside.L_meta_135871_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
