import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_219
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.and, [15, 16]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [9, 19]⟩,
        ⟨GateOp.and, [12, 19]⟩,
        ⟨GateOp.or, [18, 21]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [7, 20]⟩,
        ⟨GateOp.and, [22, 24]⟩,
        ⟨GateOp.or, [23, 25]⟩ ],
    output := 26 }

end PEqualNP.Outside.L_clb_219

theorem PEqualNP.Outside.L_clb_219 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (5805 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((5805 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_219.C, ?_, by decide, by decide, 17, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_219.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · decide +kernel
