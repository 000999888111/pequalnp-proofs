import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99153

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [15]⟩], 16⟩

private lemma fanInTwo : PEqualNP.MetaComplexity.FanInTwo circuit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]

private lemma wireOrder (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate)
    (hg : circuit.gates[k]? = some g) : ∀ a ∈ g.inputs, a < 6 + k := by
  have hk : k < 11 := by
    by_contra! h
    have hn : circuit.gates[k]? = none := List.getElem?_eq_none (by
      change 11 ≤ k
      exact h)
    rw [hn] at hg
    contradiction
  interval_cases k <;> simp [circuit] at hg <;> subst g <;> simp [or_imp, forall_and]

private lemma truthTables :
    ∀ a b c d e f : Bool,
      let x : Fin 6 → Bool := ![a, b, c, d, e, f]
      (circuit.wires (List.ofFn x)).getD 16 false =
        (220490972618776415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) ∧
      (circuit.wires (List.ofFn x)).getD 11 false =
        (17050813598342881440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

private lemma outputs (x : Fin 6 → Bool) :
    (circuit.wires (List.ofFn x)).getD 16 false =
      (220490972618776415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) ∧
    (circuit.wires (List.ofFn x)).getD 11 false =
      (17050813598342881440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  have hx : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hx] using truthTables (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_99153

theorem PEqualNP.Outside.L_meta_99153 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (220490972618776415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17050813598342881440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99153.circuit, PEqualNP.Outside.L_meta_99153.fanInTwo, by decide, PEqualNP.Outside.L_meta_99153.wireOrder,
    16, 11, by decide, by decide, ?_, ?_⟩
  · exact fun x => (PEqualNP.Outside.L_meta_99153.outputs x).1
  · exact fun x => (PEqualNP.Outside.L_meta_99153.outputs x).2
