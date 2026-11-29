import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59214
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [5, 9]⟩,
        ⟨GateOp.and, [10, 6]⟩,
        ⟨GateOp.and, [0, 5]⟩,
        ⟨GateOp.or, [9, 3]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.not, [14]⟩,
        ⟨GateOp.or, [7, 8]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.and, [18, 16]⟩,
        ⟨GateOp.or, [16, 12]⟩,
        ⟨GateOp.and, [20, 14]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59214

theorem PEqualNP.Outside.L_meta_59214 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59214.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59214.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
