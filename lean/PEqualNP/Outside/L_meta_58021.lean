import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58021
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [8, 6]⟩,
        ⟨GateOp.and, [3, 12]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58021

theorem PEqualNP.Outside.L_meta_58021 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198581 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58021.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58021.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
