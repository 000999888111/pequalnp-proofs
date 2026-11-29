import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58183
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.and, [3, 9]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [16, 14]⟩,
        ⟨GateOp.or, [17, 13]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58183

theorem PEqualNP.Outside.L_meta_58183 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491966 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58183.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58183.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
