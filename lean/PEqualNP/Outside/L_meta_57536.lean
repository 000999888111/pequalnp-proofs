import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57536
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [8, 6]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [14, 12]⟩,
        ⟨GateOp.or, [1, 15]⟩,
        ⟨GateOp.and, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57536

theorem PEqualNP.Outside.L_meta_57536 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57536.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57536.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
