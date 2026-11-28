import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57747
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.or, [11, 2]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.or, [7, 14]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [16, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57747

theorem PEqualNP.Outside.L_meta_57747 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279137977 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57747.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57747.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
