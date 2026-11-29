import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57455
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.and, [11, 7]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.and, [13, 5]⟩,
        ⟨GateOp.or, [7, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57455

theorem PEqualNP.Outside.L_meta_57455 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311993 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57455.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57455.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
