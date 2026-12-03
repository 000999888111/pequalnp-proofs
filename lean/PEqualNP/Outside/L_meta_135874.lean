import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [9, 13]⟩,
    ⟨GateOp.or, [14, 1]⟩
  ], 15⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135874_aux

theorem PEqualNP.Outside.L_meta_135874 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 10 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17076787549973565388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135874_aux.witness,
    PEqualNP.Outside.L_meta_135874_aux.h_fan,
    PEqualNP.Outside.L_meta_135874_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
