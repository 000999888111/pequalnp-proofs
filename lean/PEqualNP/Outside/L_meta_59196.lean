import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59196
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.and, [13, 7]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.or, [10, 6]⟩,
        ⟨GateOp.or, [9, 16]⟩,
        ⟨GateOp.or, [14, 17]⟩,
        ⟨GateOp.not, [19]⟩,
        ⟨GateOp.and, [18, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59196

theorem PEqualNP.Outside.L_meta_59196 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682939 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59196.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59196.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
