import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59215
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [6, 8]⟩,
        ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.or, [12, 7]⟩,
        ⟨GateOp.or, [11, 3]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.or, [15, 17]⟩,
        ⟨GateOp.or, [4, 14]⟩,
        ⟨GateOp.not, [18]⟩,
        ⟨GateOp.or, [20, 16]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59215

theorem PEqualNP.Outside.L_meta_59215 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716474 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59215.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59215.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
