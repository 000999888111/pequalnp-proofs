import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57583
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.or, [12, 5]⟩,
        ⟨GateOp.and, [0, 9]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [11, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57583

theorem PEqualNP.Outside.L_meta_57583 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549409 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57583.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57583.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
