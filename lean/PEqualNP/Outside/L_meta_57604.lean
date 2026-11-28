import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57604
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [1, 0]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.and, [11, 10]⟩,
        ⟨GateOp.or, [6, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [8, 9]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [14, 15]⟩ ],
    output := 17 }

end PEqualNP.Outside.L_meta_57604

theorem PEqualNP.Outside.L_meta_57604 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551357 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57604.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57604.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
