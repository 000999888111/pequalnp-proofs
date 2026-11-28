import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57544
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [2, 8]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.and, [11, 13]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57544

theorem PEqualNP.Outside.L_meta_57544 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442421 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57544.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57544.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
