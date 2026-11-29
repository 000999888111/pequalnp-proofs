import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67724

open PEqualNP.CircuitLowerBounds

-- Wires 0–5 are rows and 6–11 are columns. The first two gates share
-- column pairs between rows 0 and 2, and between rows 3 and 5, respectively.
-- Row 4 is all ones and enters the final disjunction directly.
def circ : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [16, 10]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [19, 11]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [22, 11]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.and, [5, 13]⟩,
    ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [21, 24]⟩,
    ⟨GateOp.or, [25, 4]⟩,
    ⟨GateOp.or, [26, 27]⟩,
    ⟨GateOp.or, [28, 29]⟩], 30⟩

-- The proof pattern follows lean/PEqualNP/Outside/L_meta_61966.lean
-- at b6ac07545c48909022af4c4be01396bc686aa56e, with a different witness.
lemma circ_monotone : PEqualNP.MetaComplexity.Monotone2 circ := by
  simp [PEqualNP.MetaComplexity.Monotone2, circ]

end PEqualNP.Outside.L_meta_67724

open PEqualNP.Outside.L_meta_67724 in
theorem PEqualNP.Outside.L_meta_67724 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 20 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26842658126 (6 * i.val + j.val)) C := by
  exact ⟨circ, circ_monotone, by decide, by decide, by decide⟩
