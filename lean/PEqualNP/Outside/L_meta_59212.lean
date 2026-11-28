import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59212
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [9, 6]⟩,
        ⟨GateOp.or, [1, 10]⟩,
        ⟨GateOp.and, [10, 7]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [9, 13]⟩,
        ⟨GateOp.or, [14, 11]⟩,
        ⟨GateOp.and, [8, 11]⟩,
        ⟨GateOp.not, [13]⟩,
        ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.or, [8, 15]⟩,
        ⟨GateOp.not, [16]⟩,
        ⟨GateOp.and, [20, 19]⟩ ],
    output := 21 }

end PEqualNP.Outside.L_meta_59212

theorem PEqualNP.Outside.L_meta_59212 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715578 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59212.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59212.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
