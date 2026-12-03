import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135861_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [13, 9]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135861_aux

theorem PEqualNP.Outside.L_meta_135861 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (15986877955235643400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135861_aux.witness,
    PEqualNP.Outside.L_meta_135861_aux.h_fan,
    PEqualNP.Outside.L_meta_135861_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
