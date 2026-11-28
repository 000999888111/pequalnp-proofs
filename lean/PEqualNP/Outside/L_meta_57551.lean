import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57551
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [9, 1]⟩,
        ⟨GateOp.or, [9, 1]⟩,
        ⟨GateOp.and, [8, 2]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.and, [5, 3]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [16, 11]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57551

theorem PEqualNP.Outside.L_meta_57551 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6474941 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57551.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57551.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
