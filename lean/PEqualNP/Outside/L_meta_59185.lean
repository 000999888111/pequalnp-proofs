import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59185
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [11, 6]⟩,
        ⟨GateOp.and, [9, 0]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.or, [10, 6]⟩,
        ⟨GateOp.or, [14, 15]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.and, [19, 14]⟩,
        ⟨GateOp.or, [20, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59185

theorem PEqualNP.Outside.L_meta_59185 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666046 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59185.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59185.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
