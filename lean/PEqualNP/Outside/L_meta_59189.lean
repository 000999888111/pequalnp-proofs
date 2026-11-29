import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59189
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [6, 14]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [4, 15]⟩,
        ⟨GateOp.or, [15, 11]⟩,
        ⟨GateOp.and, [16, 13]⟩,
        ⟨GateOp.or, [19, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59189

theorem PEqualNP.Outside.L_meta_59189 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270667582 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59189.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59189.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
