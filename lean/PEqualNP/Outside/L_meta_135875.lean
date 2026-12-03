import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135875_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [11, 3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [10, 14]⟩
  ], 15⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135875_aux

theorem PEqualNP.Outside.L_meta_135875 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧ C.size = 10 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17248766781877644800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  exact ⟨PEqualNP.Outside.L_meta_135875_aux.witness,
    PEqualNP.Outside.L_meta_135875_aux.h_fan,
    PEqualNP.Outside.L_meta_135875_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
