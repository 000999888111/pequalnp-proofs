import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135890_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [10, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_135890_aux

theorem PEqualNP.Outside.L_meta_135890 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (14987926781380180922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) :=
  ⟨PEqualNP.Outside.L_meta_135890_aux.C0, PEqualNP.Outside.L_meta_135890_aux.m0, PEqualNP.Outside.L_meta_135890_aux.r0, by decide, by decide, by decide +kernel⟩
