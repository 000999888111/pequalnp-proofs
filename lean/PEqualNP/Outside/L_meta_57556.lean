import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57556
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [3, 10]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.and, [13, 6]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [12, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57556

theorem PEqualNP.Outside.L_meta_57556 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6475189 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57556.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57556.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
