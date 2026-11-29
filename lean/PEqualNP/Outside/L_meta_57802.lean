import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57802
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [15, 0]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57802

theorem PEqualNP.Outside.L_meta_57802 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50872 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57802.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57802.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
