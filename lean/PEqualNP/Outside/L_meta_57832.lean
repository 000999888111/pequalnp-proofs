import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57832
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [6, 8]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [0, 0]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.or, [3, 12]⟩,
        ⟨GateOp.and, [9, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [14, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57832

theorem PEqualNP.Outside.L_meta_57832 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115001 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57832.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57832.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
