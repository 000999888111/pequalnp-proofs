import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57591
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [0, 9]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57591

theorem PEqualNP.Outside.L_meta_57591 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57591.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57591.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
