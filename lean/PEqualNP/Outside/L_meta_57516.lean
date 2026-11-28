import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57516
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [0, 1]⟩,
        ⟨GateOp.and, [3, 8]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [12, 10]⟩,
        ⟨GateOp.or, [9, 6]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.and, [8, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57516

theorem PEqualNP.Outside.L_meta_57516 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376885 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57516.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57516.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
