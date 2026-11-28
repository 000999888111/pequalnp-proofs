import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57508
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [12, 6]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [15, 13]⟩,
        ⟨GateOp.or, [14, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57508

theorem PEqualNP.Outside.L_meta_57508 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375851 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57508.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57508.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
