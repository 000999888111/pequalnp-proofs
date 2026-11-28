import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57982
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [7, 4]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.and, [6, 5]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.and, [9, 8]⟩,
        ⟨GateOp.or, [5, 13]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [12, 15]⟩,
        ⟨GateOp.or, [12, 16]⟩,
        ⟨GateOp.or, [16, 10]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57982

theorem PEqualNP.Outside.L_meta_57982 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181685 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57982.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57982.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
