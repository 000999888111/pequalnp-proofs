import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_187
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.or, [10, 14]⟩,
        ⟨GateOp.or, [8, 15]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.and, [16, 17]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [19, 20]⟩,
        ⟨GateOp.or, [21, 22]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [23, 24]⟩ ],
    output := 25 }

end PEqualNP.Outside.L_clb_187

theorem PEqualNP.Outside.L_clb_187 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 18 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4681 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4681 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_187.C, ?_, by decide, by decide, 18, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_clb_187.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · decide +kernel
