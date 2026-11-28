import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57788
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [3, 9]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.and, [11, 13]⟩,
        ⟨GateOp.or, [1, 12]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [10, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57788

theorem PEqualNP.Outside.L_meta_57788 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (18089 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57788.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57788.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
