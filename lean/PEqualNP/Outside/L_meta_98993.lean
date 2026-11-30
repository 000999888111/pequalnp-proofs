import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98993
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.and, [13, 10]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.or, [18, 3]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.and, [19, 16]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.not, [14]⟩], 0⟩
end PEqualNP.Outside.L_meta_98993

theorem PEqualNP.Outside.L_meta_98993 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (26774616609341439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446462525634161312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98993.C0, ?_, by decide, ?_, 23, 22, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98993.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_98993.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_98993.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
