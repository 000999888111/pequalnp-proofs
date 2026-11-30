import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98987
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [9, 5]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [0, 15]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [2, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.not, [14]⟩], 0⟩
end PEqualNP.Outside.L_meta_98987

theorem PEqualNP.Outside.L_meta_98987 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (17793668865851391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374399142046661290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98987.C0, ?_, by decide, ?_, 20, 19, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98987.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_98987.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_98987.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
