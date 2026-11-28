import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57446
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [1, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.and, [5, 1]⟩,
        ⟨GateOp.or, [0, 9]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.and, [8, 11]⟩,
        ⟨GateOp.and, [3, 7]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.or, [16, 13]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57446

theorem PEqualNP.Outside.L_meta_57446 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311603 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57446.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57446.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
