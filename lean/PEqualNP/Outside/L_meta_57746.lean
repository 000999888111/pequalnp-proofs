import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57746
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.and, [5, 6]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [5, 8]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.or, [9, 14]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.and, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57746

theorem PEqualNP.Outside.L_meta_57746 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279121727 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57746.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57746.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
