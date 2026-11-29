import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59171
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.or, [5, 13]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [16, 14]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.and, [19, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59171

theorem PEqualNP.Outside.L_meta_59171 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584114 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59171.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59171.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
