import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def shortTape : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [4, 5]⟩,
    ⟨.or, [9, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩,
    ⟨.and, [0, 3]⟩, ⟨.and, [15, 10]⟩, ⟨.and, [13, 5]⟩,
    ⟨.or, [16, 17]⟩], 14⟩

abbrev agrees (C : Circuit) (u v : ℕ) (x : Fin 6 → Bool) : Prop :=
  (C.wires (List.ofFn x)).getD u false = (69814743940991 : ℕ).testBit (tableIndex x) ∧
  (C.wires (List.ofFn x)).getD v false = (18446674257539760128 : ℕ).testBit (tableIndex x)

lemma allRows (C : Circuit) (u v : ℕ)
    (h : ∀ a b c d e f : Bool, agrees C u v ![a, b, c, d, e, f]) :
    ∀ x : Fin 6 → Bool, agrees C u v x := by
  intro x
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hx] using h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

abbrev finiteWf (C : Circuit) : Prop :=
  ∀ i : Fin C.gates.length, ∀ a ∈ C.gates[i.val].inputs, a < 6 + i.val

lemma bounds (C : Circuit) (h : finiteWf C) (k : ℕ) (g : Gate)
    (hg : C.gates[k]? = some g) : ∀ a ∈ g.inputs, a < 6 + k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  exact h ⟨k, hk⟩

set_option maxRecDepth 8192 in
lemma shortSpec : FanInTwo shortTape ∧ shortTape.size = 13 ∧ finiteWf shortTape ∧
    ∀ x : Fin 6 → Bool, agrees shortTape 14 18 x := by
  exact ⟨by simp [FanInTwo, shortTape], rfl, by decide, allRows _ _ _ (by decide)⟩

end PEqualNP.Outside.L_meta_99193

theorem PEqualNP.Outside.L_meta_99193 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (69814743940991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446674257539760128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  obtain ⟨hf, _, hw, he⟩ := PEqualNP.Outside.L_meta_99193.shortSpec
  exact ⟨PEqualNP.Outside.L_meta_99193.shortTape, hf, by decide, PEqualNP.Outside.L_meta_99193.bounds _ hw, 14, 18, by decide, by decide,
    fun x => (he x).1, fun x => (he x).2⟩
