import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57621
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [11, 5]⟩,
        ⟨GateOp.and, [7, 5]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.or, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57621

theorem PEqualNP.Outside.L_meta_57621 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584233 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57621.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57621.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
