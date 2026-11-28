import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57533
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.and, [10, 9]⟩,
        ⟨GateOp.or, [10, 6]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [6, 13]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [15, 14]⟩,
        ⟨GateOp.or, [16, 11]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57533

theorem PEqualNP.Outside.L_meta_57533 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409531 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57533.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57533.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
