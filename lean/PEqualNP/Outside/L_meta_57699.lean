import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57699
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [13, 12]⟩,
        ⟨GateOp.or, [15, 11]⟩,
        ⟨GateOp.or, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57699

theorem PEqualNP.Outside.L_meta_57699 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274860350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57699.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57699.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
