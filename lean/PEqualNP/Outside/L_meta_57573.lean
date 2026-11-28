import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57573
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.and, [5, 5]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [10, 7]⟩,
        ⟨GateOp.and, [9, 3]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.or, [11, 0]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.and, [6, 14]⟩,
        ⟨GateOp.or, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57573

theorem PEqualNP.Outside.L_meta_57573 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6524734 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57573.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57573.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
