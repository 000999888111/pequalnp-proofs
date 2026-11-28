import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57540
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [1, 7]⟩,
        ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.and, [8, 10]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.or, [14, 0]⟩,
        ⟨GateOp.or, [12, 15]⟩,
        ⟨GateOp.or, [16, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57540

theorem PEqualNP.Outside.L_meta_57540 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442047 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57540.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57540.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
