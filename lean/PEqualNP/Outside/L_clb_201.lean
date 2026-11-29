import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_201

open PEqualNP.CircuitLowerBounds

def circ : Circuit where
  gates := [
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [9, 6]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.and, [3, 12]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [24, 25]⟩]
  output := 19

theorem circ_mono : PEqualNP.MetaComplexity.Monotone2 circ := by
  simp [PEqualNP.MetaComplexity.Monotone2, circ]

theorem circ_rep : PEqualNP.Represents.Represents
    (fun u v : Fin 4 => (4732 : ℕ).testBit (4 * u.val + v.val)) circ := by
  decide

theorem circ_rep_comp : PEqualNP.Represents.Represents
    (fun u v : Fin 4 => !((4732 : ℕ).testBit (4 * u.val + v.val))) { circ with output := 26 } := by
  decide

end PEqualNP.Outside.L_clb_201

theorem PEqualNP.Outside.L_clb_201 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4732 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4732 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_201.circ, PEqualNP.Outside.L_clb_201.circ_mono, by decide, by decide,
    26, by decide, PEqualNP.Outside.L_clb_201.circ_rep, PEqualNP.Outside.L_clb_201.circ_rep_comp⟩
