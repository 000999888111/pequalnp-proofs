import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59205
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 3]⟩,
        ⟨GateOp.or, [0, 4]⟩,
        ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.or, [8, 2]⟩,
        ⟨GateOp.and, [7, 6]⟩,
        ⟨GateOp.or, [6, 5]⟩,
        ⟨GateOp.not, [9]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [12, 11]⟩,
        ⟨GateOp.or, [8, 13]⟩,
        ⟨GateOp.and, [14, 15]⟩,
        ⟨GateOp.or, [0, 16]⟩,
        ⟨GateOp.not, [3]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [19, 17]⟩,
        ⟨GateOp.or, [3, 4]⟩ ],
    output := 20 }

end PEqualNP.Outside.L_meta_59205

theorem PEqualNP.Outside.L_meta_59205 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699445 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59205.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_59205.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
