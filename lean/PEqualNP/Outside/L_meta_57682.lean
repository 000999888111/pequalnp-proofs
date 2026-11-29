import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57682
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [9, 4]⟩,
        ⟨GateOp.or, [11, 10]⟩,
        ⟨GateOp.and, [10, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57682

theorem PEqualNP.Outside.L_meta_57682 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715577 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57682.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57682.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
