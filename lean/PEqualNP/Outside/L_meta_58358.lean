import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58358
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [10, 4]⟩,
        ⟨GateOp.and, [8, 11]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.or, [8, 15]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [17, 16]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58358

theorem PEqualNP.Outside.L_meta_58358 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279105341 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58358.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58358.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
