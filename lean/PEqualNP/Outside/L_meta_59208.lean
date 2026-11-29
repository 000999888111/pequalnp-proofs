import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59208
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [3, 5]⟩,
        ⟨GateOp.and, [2, 9]⟩,
        ⟨GateOp.or, [10, 5]⟩,
        ⟨GateOp.or, [11, 7]⟩,
        ⟨GateOp.or, [8, 12]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [1, 16]⟩,
        ⟨GateOp.and, [17, 15]⟩,
        ⟨GateOp.or, [14, 10]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [18, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59208

theorem PEqualNP.Outside.L_meta_59208 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699833 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59208.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59208.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
