import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99019
open PEqualNP.CircuitLowerBounds
def C0 : Circuit := ⟨[⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.not, [16]⟩], 0⟩
end PEqualNP.Outside.L_meta_99019

theorem PEqualNP.Outside.L_meta_99019 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (3364391057407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446736311271983104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99019.C0, ?_, by decide, ?_, 17, 15, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99019.C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have key : ∀ k (h : k < PEqualNP.Outside.L_meta_99019.C0.gates.length),
        ∀ a ∈ (PEqualNP.Outside.L_meta_99019.C0.gates[k]'h).inputs, a < 6 + k := by decide
    exact key k hlt
  · decide +kernel
  · decide +kernel
