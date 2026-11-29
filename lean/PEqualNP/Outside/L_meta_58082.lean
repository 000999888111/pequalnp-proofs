import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58082
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58082

theorem PEqualNP.Outside.L_meta_58082 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311731 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58082.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58082.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
