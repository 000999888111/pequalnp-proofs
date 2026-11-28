import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57566
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 4]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [5, 0]⟩,
        ⟨GateOp.or, [7, 7]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.or, [3, 0]⟩,
        ⟨GateOp.and, [10, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.and, [14, 13]⟩,
        ⟨GateOp.or, [15, 6]⟩,
        ⟨GateOp.or, [8, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57566

theorem PEqualNP.Outside.L_meta_57566 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6507960 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57566.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57566.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
