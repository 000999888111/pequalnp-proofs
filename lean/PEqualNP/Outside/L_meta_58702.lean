import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58702
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [1, 8]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [0, 11]⟩,
        ⟨GateOp.and, [13, 15]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [14, 17]⟩,
        ⟨GateOp.or, [16, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58702

theorem PEqualNP.Outside.L_meta_58702 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585662 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58702.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58702.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
