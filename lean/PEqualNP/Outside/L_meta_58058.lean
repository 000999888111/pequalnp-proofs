import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58058
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [13, 2]⟩,
        ⟨GateOp.or, [11, 3]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [10, 16]⟩,
        ⟨GateOp.and, [9, 9]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58058

theorem PEqualNP.Outside.L_meta_58058 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313784 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58058.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58058.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
