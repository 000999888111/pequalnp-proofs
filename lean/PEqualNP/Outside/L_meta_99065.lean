import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99065
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.and, [8, 11]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.and, [14, 15]⟩,
    ⟨GateOp.or, [11, 16]⟩,
    ⟨GateOp.not, [17]⟩], 0⟩
end PEqualNP.Outside.L_meta_99065

theorem PEqualNP.Outside.L_meta_99065 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (366537561943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446718409814616232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99065.C0, ?_, by decide, ?_, 18, 16, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99065.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99065.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99065.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
