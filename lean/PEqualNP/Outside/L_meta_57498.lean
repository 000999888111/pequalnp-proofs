import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57498
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.and, [0, 13]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57498

theorem PEqualNP.Outside.L_meta_57498 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375347 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57498.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57498.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
