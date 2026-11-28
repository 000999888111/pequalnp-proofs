import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57523
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.and, [6, 10]⟩,
        ⟨GateOp.or, [13, 7]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.and, [3, 11]⟩ ],
    output := 16 }

end PEqualNP.Outside.L_meta_57523

theorem PEqualNP.Outside.L_meta_57523 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6408629 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57523.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57523.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
