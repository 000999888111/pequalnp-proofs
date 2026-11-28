import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58706
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.and, [0, 8]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [10, 1]⟩,
        ⟨GateOp.or, [13, 0]⟩,
        ⟨GateOp.and, [9, 14]⟩,
        ⟨GateOp.or, [9, 14]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [15, 11]⟩,
        ⟨GateOp.or, [17, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58706

theorem PEqualNP.Outside.L_meta_58706 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649528 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58706.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58706.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
