import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57965
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [5, 3]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [6, 1]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [11, 1]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.and, [0, 7]⟩,
        ⟨GateOp.or, [14, 13]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [16, 15]⟩,
        ⟨GateOp.or, [17, 12]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57965

theorem PEqualNP.Outside.L_meta_57965 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180909 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57965.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57965.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
