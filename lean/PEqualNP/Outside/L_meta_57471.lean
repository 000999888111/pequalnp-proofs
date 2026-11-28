import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57471
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.or, [9, 1]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.or, [16, 14]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57471

theorem PEqualNP.Outside.L_meta_57471 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345405 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57471.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57471.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
