import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58057
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [1, 12]⟩,
        ⟨GateOp.or, [7, 13]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [14, 16]⟩,
        ⟨GateOp.and, [17, 11]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58057

theorem PEqualNP.Outside.L_meta_58057 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313656 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58057.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58057.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
