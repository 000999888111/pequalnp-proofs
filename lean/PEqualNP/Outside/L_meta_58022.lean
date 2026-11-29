import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58022
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [11, 3]⟩,
        ⟨GateOp.or, [12, 6]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [15, 14]⟩,
        ⟨GateOp.or, [17, 9]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58022

theorem PEqualNP.Outside.L_meta_58022 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198588 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58022.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58022.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
