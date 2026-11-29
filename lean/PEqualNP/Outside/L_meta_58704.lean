import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58704
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [5, 17]⟩,
        ⟨GateOp.or, [16, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58704

theorem PEqualNP.Outside.L_meta_58704 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649386 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58704.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58704.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
