import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59207
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [8, 5]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.and, [9, 7]⟩,
        ⟨GateOp.or, [5, 12]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [16, 7]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [10, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59207

theorem PEqualNP.Outside.L_meta_59207 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699710 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59207.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59207.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
