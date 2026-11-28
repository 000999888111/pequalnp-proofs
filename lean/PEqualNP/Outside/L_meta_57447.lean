import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57447
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [9, 5]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [11, 3]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.or, [12, 7]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57447

theorem PEqualNP.Outside.L_meta_57447 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311609 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57447.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57447.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
