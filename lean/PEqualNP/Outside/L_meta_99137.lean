import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99137

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ord_chk : ∀ k : Fin C.gates.length, ∀ a ∈ (C.gates.get k).inputs, a < 6 + k.val := by
  decide +kernel

theorem ord : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g h a ha
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ord_chk ⟨k, hk⟩ a ha

set_option maxRecDepth 100000 in
theorem wa : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 19 false = (1095268250623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wb : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 16 false = (18446742977027016704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99137

theorem PEqualNP.Outside.L_meta_99137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1095268250623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446742977027016704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_99137.C, PEqualNP.Outside.L_meta_99137.fint, by decide, PEqualNP.Outside.L_meta_99137.ord, 19, 16, by decide, by decide, PEqualNP.Outside.L_meta_99137.wa, PEqualNP.Outside.L_meta_99137.wb⟩
