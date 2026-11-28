import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57493
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.or, [3, 11]⟩,
        ⟨GateOp.or, [5, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [14, 12]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [6, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57493

theorem PEqualNP.Outside.L_meta_57493 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6374825 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57493.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57493.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
