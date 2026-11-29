import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57770
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.and, [10, 8]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.or, [12, 13]⟩,
        ⟨GateOp.or, [8, 10]⟩,
        ⟨GateOp.and, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57770

theorem PEqualNP.Outside.L_meta_57770 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815975867 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57770.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57770.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
