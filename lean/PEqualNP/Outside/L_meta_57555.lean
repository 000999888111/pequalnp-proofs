import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57555
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [9, 3]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.and, [11, 2]⟩,
        ⟨GateOp.and, [0, 8]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.or, [10, 14]⟩,
        ⟨GateOp.or, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57555

theorem PEqualNP.Outside.L_meta_57555 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6475070 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57555.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57555.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
