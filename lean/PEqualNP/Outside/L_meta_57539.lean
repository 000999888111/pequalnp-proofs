import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57539
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [4, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [10, 9]⟩,
        ⟨GateOp.and, [11, 12]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57539

theorem PEqualNP.Outside.L_meta_57539 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409660 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57539.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57539.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
