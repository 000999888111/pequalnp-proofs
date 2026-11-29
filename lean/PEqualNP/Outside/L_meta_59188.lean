import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59188
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.or, [12, 0]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.and, [10, 1]⟩,
        ⟨GateOp.or, [16, 8]⟩,
        ⟨GateOp.or, [17, 9]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [15, 18]⟩,
        ⟨GateOp.and, [10, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59188

theorem PEqualNP.Outside.L_meta_59188 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270667581 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59188.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59188.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
