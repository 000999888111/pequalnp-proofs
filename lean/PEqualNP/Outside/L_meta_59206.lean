import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59206
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 4]⟩,
        ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [2, 7]⟩,
        ⟨GateOp.and, [2, 2]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.and, [0, 10]⟩,
        ⟨GateOp.and, [9, 4]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.or, [5, 13]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.not, [15]⟩,
        ⟨GateOp.and, [5, 11]⟩,
        ⟨GateOp.and, [17, 16]⟩,
        ⟨GateOp.or, [18, 12]⟩,
        ⟨GateOp.or, [20, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59206

theorem PEqualNP.Outside.L_meta_59206 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699454 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59206.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59206.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
