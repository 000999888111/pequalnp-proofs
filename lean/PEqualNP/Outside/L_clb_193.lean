import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_193
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.and, [10, 13]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [4, 9]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.or, [6, 19]⟩,
        ⟨GateOp.or, [3, 18]⟩,
        ⟨GateOp.or, [18, 19]⟩,
        ⟨GateOp.and, [20, 21]⟩,
        ⟨GateOp.and, [17, 22]⟩,
        ⟨GateOp.or, [23, 24]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_clb_193

theorem PEqualNP.Outside.L_clb_193 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4700 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4700 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_193.C, ?_, by decide, by decide, 25, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_193.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · decide +kernel
