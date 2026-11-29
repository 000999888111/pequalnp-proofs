import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59175
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.and, [8, 6]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.or, [12, 6]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.or, [15, 9]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [0, 18]⟩,
        ⟨GateOp.or, [14, 16]⟩,
        ⟨GateOp.not, [18]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59175

theorem PEqualNP.Outside.L_meta_59175 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649646 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59175.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59175.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
