import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57753
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.and, [4, 5]⟩,
        ⟨GateOp.and, [3, 5]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.and, [10, 10]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.and, [13, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57753

theorem PEqualNP.Outside.L_meta_57753 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (281267899 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57753.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57753.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
