import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58703
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 5]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.or, [6, 9]⟩,
        ⟨GateOp.and, [2, 11]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.or, [10, 16]⟩,
        ⟨GateOp.not, [17]⟩,
        ⟨GateOp.or, [15, 18]⟩ ],
    output := 19 }

end PEqualNP.Outside.L_meta_58703

theorem PEqualNP.Outside.L_meta_58703 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649382 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58703.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58703.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
