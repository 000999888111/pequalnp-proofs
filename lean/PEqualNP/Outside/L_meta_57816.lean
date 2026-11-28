import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57816
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.or, [6, 11]⟩,
        ⟨GateOp.and, [2, 3]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.or, [4, 14]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [15, 16]⟩,
        ⟨GateOp.not, [17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57816

theorem PEqualNP.Outside.L_meta_57816 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114610 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57816.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57816.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
