import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57491
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [10, 7]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [12, 14]⟩,
        ⟨GateOp.or, [0, 15]⟩,
        ⟨GateOp.and, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57491

theorem PEqualNP.Outside.L_meta_57491 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374575 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57491.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57491.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
