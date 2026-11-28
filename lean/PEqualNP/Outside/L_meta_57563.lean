import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57563
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57563

theorem PEqualNP.Outside.L_meta_57563 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507699 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57563.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57563.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
