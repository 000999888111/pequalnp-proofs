import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99135

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩,
    ⟨.and, [0, 2]⟩, ⟨.and, [12, 3]⟩, ⟨.and, [13, 5]⟩,
    ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩], 16⟩

private theorem fanIn : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bounded : ∀ k : Fin 11,
    ∀ a ∈ (witness.gates[k.val]?.getD ⟨.not, []⟩).inputs, a < 6 + k.val := by
  decide +kernel

private theorem ordered (k : ℕ) (g : Gate)
    (hg : witness.gates[k]? = some g) : ∀ a ∈ g.inputs, a < 6 + k := by
  have hk : k < witness.gates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hg
    cases hg
  have h := bounded ⟨k, hk⟩
  change (∀ a ∈ (witness.gates[k]?.getD ⟨.not, []⟩).inputs, a < 6 + k) at h
  rw [hg] at h
  exact h

private theorem truthTables : ∀ a b c d e f : Bool,
    let x : Fin 6 → Bool := ![a, b, c, d, e, f]
    (witness.wires (List.ofFn x)).getD 16 false = (35180161351679 : ℕ).testBit (tableIndex x) ∧
    (witness.wires (List.ofFn x)).getD 11 false = (18446673709176111104 : ℕ).testBit (tableIndex x) := by
  decide +kernel

private theorem outputs (x : Fin 6 → Bool) :
    (witness.wires (List.ofFn x)).getD 16 false = (35180161351679 : ℕ).testBit (tableIndex x) ∧
    (witness.wires (List.ofFn x)).getD 11 false = (18446673709176111104 : ℕ).testBit (tableIndex x) := by
  have h : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  have tables := truthTables (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  dsimp only at tables
  rwa [h] at tables

end PEqualNP.Outside.L_meta_99135

theorem PEqualNP.Outside.L_meta_99135 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35180161351679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446673709176111104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  open PEqualNP.Outside.L_meta_99135 in
  exact ⟨witness, fanIn, by decide, ordered, 16, 11, by decide, by decide,
    fun x => (outputs x).1, fun x => (outputs x).2⟩
