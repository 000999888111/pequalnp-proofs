import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99181
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [13, 3]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.not, [17]⟩,
    ⟨GateOp.not, [15]⟩], 0⟩
end PEqualNP.Outside.L_meta_99181

theorem PEqualNP.Outside.L_meta_99181 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35181003489279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446708892701868032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99181.C0, ?_, by decide, ?_, 20, 18, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99181.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99181.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99181.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
