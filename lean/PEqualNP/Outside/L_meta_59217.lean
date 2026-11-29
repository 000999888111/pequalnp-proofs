import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59217
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [11, 4]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.and, [13, 12]⟩,
        ⟨GateOp.or, [17, 16]⟩,
        ⟨GateOp.or, [16, 16]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [15, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59217

theorem PEqualNP.Outside.L_meta_59217 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716606 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59217.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59217.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
