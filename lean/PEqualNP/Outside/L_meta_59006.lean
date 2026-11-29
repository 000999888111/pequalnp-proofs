import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59006
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.or, [3, 8]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.and, [9, 12]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [16, 17]⟩,
        ⟨GateOp.or, [14, 18]⟩,
        ⟨GateOp.or, [15, 19]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59006

theorem PEqualNP.Outside.L_meta_59006 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584882 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59006.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59006.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
