import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57578
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.and, [0, 8]⟩,
        ⟨GateOp.or, [2, 9]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [0, 8]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.or, [10, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57578

theorem PEqualNP.Outside.L_meta_57578 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (12799678 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57578.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57578.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
