import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135865_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.and, [8, 13]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135865_aux

theorem PEqualNP.Outside.L_meta_135865 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17653265001780914688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135865_aux.witness,
    PEqualNP.Outside.L_meta_135865_aux.h_fan,
    PEqualNP.Outside.L_meta_135865_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
