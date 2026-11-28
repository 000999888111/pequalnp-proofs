import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57783
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [2, 10]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [6, 15]⟩,
        ⟨GateOp.or, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57783

theorem PEqualNP.Outside.L_meta_57783 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17050 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57783.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57783.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
