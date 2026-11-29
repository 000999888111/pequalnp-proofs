import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57612
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [12, 5]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.or, [13, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57612

theorem PEqualNP.Outside.L_meta_57612 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583206 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57612.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57612.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
