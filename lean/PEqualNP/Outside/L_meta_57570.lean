import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57570
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.or, [2, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.and, [10, 7]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [3, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [9, 8]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.or, [11, 16]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57570

theorem PEqualNP.Outside.L_meta_57570 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6508350 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57570.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57570.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
