import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57843
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.and, [7, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.or, [11, 1]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.and, [11, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [13, 17]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57843

theorem PEqualNP.Outside.L_meta_57843 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116917 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57843.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57843.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
