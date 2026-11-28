import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57618
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.and, [1, 7]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [16, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57618

theorem PEqualNP.Outside.L_meta_57618 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583985 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57618.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57618.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
