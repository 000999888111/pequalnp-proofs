import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57512
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 2]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.and, [8, 1]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [12, 1]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57512

theorem PEqualNP.Outside.L_meta_57512 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376381 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57512.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57512.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
