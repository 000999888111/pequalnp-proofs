import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59194
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [3, 1]⟩,
        ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [2, 5]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.and, [7, 10]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.and, [0, 9]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [0, 11]⟩,
        ⟨GateOp.and, [17, 18]⟩,
        ⟨GateOp.or, [16, 20]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59194

theorem PEqualNP.Outside.L_meta_59194 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682804 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59194.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59194.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
