import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57522
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 1]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [1, 7]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.and, [9, 14]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57522

theorem PEqualNP.Outside.L_meta_57522 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408627 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57522.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57522.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
