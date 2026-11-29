import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58177
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [13, 2]⟩,
        ⟨GateOp.and, [11, 7]⟩,
        ⟨GateOp.or, [15, 12]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58177

theorem PEqualNP.Outside.L_meta_58177 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491578 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58177.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58177.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
