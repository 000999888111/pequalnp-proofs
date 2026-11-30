import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98971

open PEqualNP.CircuitLowerBounds

private def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.not, [14]⟩], 19⟩

private theorem orderedFin :
    ∀ k : Fin circuit.gates.length, ∀ a ∈ circuit.gates[k].inputs, a < 6 + k.val := by
  decide +kernel

private theorem ordered (k : ℕ) (g : Gate) (h : circuit.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 6 + k := by
  obtain ⟨hk, hg⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hg]
  exact orderedFin ⟨k, hk⟩

private theorem fanin : PEqualNP.MetaComplexity.FanInTwo circuit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]

set_option maxRecDepth 2000 in
private theorem truth : ∀ a b c d e f : Bool,
    (circuit.wires (List.ofFn ![a, b, c, d, e, f])).getD 19 false =
      (375829803795693375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![a, b, c, d, e, f]) ∧
    (circuit.wires (List.ofFn ![a, b, c, d, e, f])).getD 18 false =
      (18446744069413469934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![a, b, c, d, e, f]) := by
  decide +kernel

private theorem fromTruth (x : Fin 6 → Bool) :
    (circuit.wires (List.ofFn x)).getD 19 false =
      (375829803795693375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) ∧
    (circuit.wires (List.ofFn x)).getD 18 false =
      (18446744069413469934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact truth (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_98971

theorem PEqualNP.Outside.L_meta_98971 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (375829803795693375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446744069413469934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  open PEqualNP.Outside.L_meta_98971 in
  exact ⟨circuit, fanin, by decide, ordered, 19, 18, by decide, by decide,
    fun x => (fromTruth x).1, fun x => (fromTruth x).2⟩
