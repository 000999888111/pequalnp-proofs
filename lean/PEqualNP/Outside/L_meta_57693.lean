import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57693
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [11, 6]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.or, [13, 7]⟩,
        ⟨GateOp.and, [15, 14]⟩,
        ⟨GateOp.not, [16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57693

theorem PEqualNP.Outside.L_meta_57693 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274844078 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57693.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57693.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
