import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59216
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [10, 4]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.or, [12, 5]⟩,
        ⟨GateOp.or, [11, 4]⟩,
        ⟨GateOp.or, [14, 6]⟩,
        ⟨GateOp.and, [6, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.or, [9, 17]⟩,
        ⟨GateOp.or, [19, 18]⟩,
        ⟨GateOp.not, [0]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59216

theorem PEqualNP.Outside.L_meta_59216 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716478 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59216.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59216.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
