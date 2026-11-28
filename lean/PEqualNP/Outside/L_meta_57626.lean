import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57626
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [16, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57626

theorem PEqualNP.Outside.L_meta_57626 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584754 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57626.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57626.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
