import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57449
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.or, [4, 1]⟩,
        ⟨GateOp.or, [8, 5]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [9, 3]⟩,
        ⟨GateOp.and, [2, 11]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.and, [14, 12]⟩,
        ⟨GateOp.or, [13, 15]⟩,
        ⟨GateOp.or, [7, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57449

theorem PEqualNP.Outside.L_meta_57449 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311614 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57449.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57449.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
