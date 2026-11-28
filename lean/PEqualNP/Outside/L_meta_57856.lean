import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57856
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 5]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [0, 6]⟩,
        ⟨GateOp.or, [10, 12]⟩,
        ⟨GateOp.and, [13, 2]⟩,
        ⟨GateOp.and, [13, 11]⟩,
        ⟨GateOp.not, [12]⟩,
        ⟨GateOp.or, [14, 7]⟩,
        ⟨GateOp.or, [17, 15]⟩ ],
    output := 18 }

end PEqualNP.Outside.L_meta_57856

theorem PEqualNP.Outside.L_meta_57856 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147632 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57856.C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57856.C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
