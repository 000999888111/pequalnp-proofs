import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57784
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [11, 16]⟩,
        ⟨GateOp.and, [15, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57784

theorem PEqualNP.Outside.L_meta_57784 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17052 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57784.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57784.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
