import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57646
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [8, 7]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [11, 8]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [14, 12]⟩,
        ⟨GateOp.or, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57646

theorem PEqualNP.Outside.L_meta_57646 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649915 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57646.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57646.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
