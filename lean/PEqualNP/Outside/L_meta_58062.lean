import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58062
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [11, 7]⟩,
        ⟨GateOp.or, [2, 12]⟩,
        ⟨GateOp.or, [15, 9]⟩,
        ⟨GateOp.and, [16, 14]⟩,
        ⟨GateOp.and, [4, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58062

theorem PEqualNP.Outside.L_meta_58062 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2330430 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58062.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58062.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
