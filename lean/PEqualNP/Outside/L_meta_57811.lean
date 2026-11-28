import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57811
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [0, 14]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [15, 16]⟩,
        ⟨GateOp.and, [12, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57811

theorem PEqualNP.Outside.L_meta_57811 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113982 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57811.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57811.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
