import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57764
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.and, [5, 4]⟩,
        ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.or, [11, 9]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57764

theorem PEqualNP.Outside.L_meta_57764 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815942079 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57764.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57764.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
