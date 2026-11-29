import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59191
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 3]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [1, 6]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [11, 12]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.and, [13, 14]⟩,
        ⟨GateOp.or, [9, 7]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [11, 4]⟩,
        ⟨GateOp.or, [17, 12]⟩,
        ⟨GateOp.and, [20, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59191

theorem PEqualNP.Outside.L_meta_59191 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682554 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59191.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59191.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
