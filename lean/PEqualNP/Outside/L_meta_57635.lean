import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57635
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 1]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [1, 12]⟩,
        ⟨GateOp.or, [14, 0]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.or, [13, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57635

theorem PEqualNP.Outside.L_meta_57635 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585663 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57635.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57635.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
