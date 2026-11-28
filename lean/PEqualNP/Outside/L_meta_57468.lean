import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57468
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.and, [2, 6]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.and, [11, 11]⟩,
        ⟨GateOp.or, [3, 10]⟩,
        ⟨GateOp.or, [13, 14]⟩,
        ⟨GateOp.and, [15, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57468

theorem PEqualNP.Outside.L_meta_57468 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344749 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57468.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57468.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
