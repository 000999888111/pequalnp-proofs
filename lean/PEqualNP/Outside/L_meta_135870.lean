import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [13, 12]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135870_aux

theorem PEqualNP.Outside.L_meta_135870 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18424156276711720068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135870_aux.witness,
    PEqualNP.Outside.L_meta_135870_aux.h_fan,
    PEqualNP.Outside.L_meta_135870_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
