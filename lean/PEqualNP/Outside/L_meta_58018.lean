import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58018
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.and, [3, 11]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.not, [1]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_58018

theorem PEqualNP.Outside.L_meta_58018 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198578 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58018.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58018.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
