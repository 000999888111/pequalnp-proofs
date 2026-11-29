import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72214

open PEqualNP.CircuitLowerBounds

-- Share the row selector for rows 1 and 4 between columns 1 and 2.
def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [10, 2]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [6, 11]⟩,
    ⟨GateOp.and, [7, 12]⟩,
    ⟨GateOp.and, [8, 2]⟩,
    ⟨GateOp.and, [9, 13]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩], 21⟩


-- The finite checks follow lean/PEqualNP/Outside/L_meta_61780.lean
-- at af001f9756b5af3d67e61624c4b783efd807e630, with the circuit and table replaced.
lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

lemma witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide

lemma witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658211 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_72214

theorem PEqualNP.Outside.L_meta_72214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658211 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72214.witness, PEqualNP.Outside.L_meta_72214.witness_fanInTwo,
    PEqualNP.Outside.L_meta_72214.witness_readsBack, by decide,
    PEqualNP.Outside.L_meta_72214.witness_represents⟩
