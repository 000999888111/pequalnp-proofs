import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59211
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.or, [11, 14]⟩,
        ⟨GateOp.and, [6, 12]⟩,
        ⟨GateOp.and, [0, 8]⟩,
        ⟨GateOp.or, [5, 16]⟩,
        ⟨GateOp.or, [17, 18]⟩,
        ⟨GateOp.or, [13, 19]⟩,
        ⟨GateOp.and, [15, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59211

theorem PEqualNP.Outside.L_meta_59211 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270700220 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59211.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59211.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
