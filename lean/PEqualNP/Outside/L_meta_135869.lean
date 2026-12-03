import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [11, 8]⟩,
    ⟨GateOp.or, [3, 12]⟩,
    ⟨GateOp.and, [10, 13]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135869_aux

theorem PEqualNP.Outside.L_meta_135869 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18376374251410881274 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135869_aux.witness,
    PEqualNP.Outside.L_meta_135869_aux.h_fan,
    PEqualNP.Outside.L_meta_135869_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
