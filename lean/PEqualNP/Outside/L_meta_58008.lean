import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58008
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [9, 2]⟩,
        ⟨GateOp.or, [10, 1]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.and, [0, 13]⟩,
        ⟨GateOp.and, [8, 14]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.and, [1, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58008

theorem PEqualNP.Outside.L_meta_58008 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2197417 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58008.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58008.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
