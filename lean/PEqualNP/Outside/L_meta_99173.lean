import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99173

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

-- Wire 11 computes the second table and also feeds the first output at wire 16.
private def circuit : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.not, [15]⟩
  ], 16⟩

private lemma fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma earlierInputs :
    ∀ k : Fin 11, (circuit.gates[k.val]?.map fun g =>
      g.inputs.all (fun a => decide (a < 6 + k.val))) = some true := by
  decide +kernel

private lemma topology :
    ∀ (k : ℕ) (g : Gate), circuit.gates[k]? = some g →
      ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg a ha
  have hk : k < 11 := (List.getElem?_eq_some_iff.mp hg).choose
  have h := earlierInputs ⟨k, hk⟩
  change (circuit.gates[k]?.map _) = some true at h
  rw [hg] at h
  have hall : g.inputs.all (fun a => decide (a < 6 + k)) = true :=
    Option.some.inj h
  exact of_decide_eq_true (List.all_eq_true.mp hall a ha)

private lemma firstOutput :
    ∀ x : Fin 6 → Bool, (circuit.wires (List.ofFn x)).getD 16 false =
      (364526652461358911 : ℕ).testBit (tableIndex x) := by
  decide +kernel

private lemma secondOutput :
    ∀ x : Fin 6 → Bool, (circuit.wires (List.ofFn x)).getD 11 false =
      (18082217420709216448 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99173

theorem PEqualNP.Outside.L_meta_99173 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (364526652461358911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18082217420709216448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  exact ⟨PEqualNP.Outside.L_meta_99173.circuit, PEqualNP.Outside.L_meta_99173.fanIn, by decide,
    PEqualNP.Outside.L_meta_99173.topology, 16, 11, by decide, by decide,
    PEqualNP.Outside.L_meta_99173.firstOutput, PEqualNP.Outside.L_meta_99173.secondOutput⟩
