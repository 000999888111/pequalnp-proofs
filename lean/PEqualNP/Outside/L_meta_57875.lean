import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57875
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [6, 0]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.not, [2]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.or, [9, 9]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [1, 12]⟩,
        ⟨GateOp.and, [1, 12]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [13, 10]⟩,
        ⟨GateOp.or, [17, 15]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57875

theorem PEqualNP.Outside.L_meta_57875 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2149691 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57875.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57875.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
