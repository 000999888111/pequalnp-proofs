import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58023
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.and, [9, 3]⟩,
        ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.or, [8, 11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.and, [15, 13]⟩,
        ⟨GateOp.and, [1, 12]⟩,
        ⟨GateOp.or, [16, 12]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_58023

theorem PEqualNP.Outside.L_meta_58023 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198711 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58023.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_58023.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
