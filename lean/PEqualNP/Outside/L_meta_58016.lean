import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58016
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.and, [10, 6]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [14, 3]⟩,
        ⟨GateOp.and, [8, 15]⟩,
        ⟨GateOp.or, [13, 16]⟩,
        ⟨GateOp.or, [17, 12]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58016

theorem PEqualNP.Outside.L_meta_58016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198326 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58016.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58016.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
