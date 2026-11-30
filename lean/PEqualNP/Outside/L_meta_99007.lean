import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99007

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.or,  [3, 5]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or,  [2, 3]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.or,  [7, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [0, 3]⟩,
        ⟨GateOp.or,  [2, 12]⟩,
        ⟨GateOp.and, [1, 13]⟩,
        ⟨GateOp.or,  [7, 14]⟩ ]
    output := 11 }

lemma fanInTwo_witness : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

lemma readsBack_witness :
    ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k := by
  intro k g hk
  match k with
  | 0 => simp [witness] at hk; subst hk; decide
  | 1 => simp [witness] at hk; subst hk; decide
  | 2 => simp [witness] at hk; subst hk; decide
  | 3 => simp [witness] at hk; subst hk; decide
  | 4 => simp [witness] at hk; subst hk; decide
  | 5 => simp [witness] at hk; subst hk; decide
  | 6 => simp [witness] at hk; subst hk; decide
  | 7 => simp [witness] at hk; subst hk; decide
  | 8 => simp [witness] at hk; subst hk; decide
  | 9 => simp [witness] at hk; subst hk; decide
  | 10 => simp [witness] at hk; subst hk; decide
  | k + 11 => simp [witness] at hk

lemma wire11_ok : ∀ x : Fin 5 → Bool,
    (witness.wires (List.ofFn x)).getD 11 false =
      (2044735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

lemma wire15_ok : ∀ x : Fin 5 → Bool,
    (witness.wires (List.ofFn x)).getD 15 false =
      (4292921536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_99007

theorem PEqualNP.Outside.L_meta_99007 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (2044735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (4292921536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99007.witness,
    PEqualNP.Outside.L_meta_99007.fanInTwo_witness,
    by decide,
    PEqualNP.Outside.L_meta_99007.readsBack_witness,
    11, 15, by decide, by decide,
    PEqualNP.Outside.L_meta_99007.wire11_ok,
    PEqualNP.Outside.L_meta_99007.wire15_ok⟩
