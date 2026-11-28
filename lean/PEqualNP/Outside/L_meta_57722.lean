import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57722
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [4, 12]⟩,
        ⟨GateOp.and, [13, 9]⟩,
        ⟨GateOp.or, [10, 14]⟩,
        ⟨GateOp.or, [7, 15]⟩,
        ⟨GateOp.not, [16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57722

theorem PEqualNP.Outside.L_meta_57722 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274909873 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57722.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57722.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
