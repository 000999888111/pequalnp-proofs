import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99151

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩], 19⟩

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
theorem wa : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 19 false = (19787774164991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wb : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 18 false = (12286006702733524992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99151

theorem PEqualNP.Outside.L_meta_99151 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (19787774164991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12286006702733524992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_99151.C, PEqualNP.Outside.L_meta_99151.fint, by decide, PEqualNP.Outside.L_meta_99151.ord, 19, 18, by decide, by decide, PEqualNP.Outside.L_meta_99151.wa, PEqualNP.Outside.L_meta_99151.wb⟩
