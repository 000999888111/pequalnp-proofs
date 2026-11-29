import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59172
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 5]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.or, [8, 4]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.and, [8, 8]⟩,
        ⟨GateOp.and, [11, 0]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.and, [7, 11]⟩,
        ⟨GateOp.or, [6, 14]⟩,
        ⟨GateOp.or, [0, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [13, 1]⟩,
        ⟨GateOp.or, [17, 12]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [19, 18]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59172

theorem PEqualNP.Outside.L_meta_59172 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584626 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59172.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59172.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
