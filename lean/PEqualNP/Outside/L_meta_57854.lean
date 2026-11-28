import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57854
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.and, [1, 10]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.or, [5, 14]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [16, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57854

theorem PEqualNP.Outside.L_meta_57854 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147622 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57854.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57854.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
