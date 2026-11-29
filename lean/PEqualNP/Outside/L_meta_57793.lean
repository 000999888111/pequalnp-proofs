import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57793
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [12, 0]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [14, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [13, 15]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57793

theorem PEqualNP.Outside.L_meta_57793 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (49816 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57793.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57793.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
