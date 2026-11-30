import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99021
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [9, 0]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [12, 11]⟩,
    ⟨GateOp.and, [10, 10]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [7, 13]⟩,
    ⟨GateOp.not, [2]⟩], 0⟩
end PEqualNP.Outside.L_meta_99021

theorem PEqualNP.Outside.L_meta_99021 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (375774829123950079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18070969210225863168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99021.C0, ?_, by decide, ?_, 15, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99021.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99021.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99021.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
