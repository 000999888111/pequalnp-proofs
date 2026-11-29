import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58077
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [11, 7]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.and, [12, 10]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.and, [4, 13]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [15, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58077

theorem PEqualNP.Outside.L_meta_58077 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311461 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58077.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58077.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
