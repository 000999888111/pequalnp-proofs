import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59195
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.and, [14, 11]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.and, [19, 14]⟩,
        ⟨GateOp.or, [7, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59195

theorem PEqualNP.Outside.L_meta_59195 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682814 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59195.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59195.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
