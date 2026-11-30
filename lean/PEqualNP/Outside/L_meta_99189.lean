import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99189

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [16, 18]⟩], 19⟩

private theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem earlier (k : ℕ) (g : Gate) (hg : witness.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 6 + k := by
  have hk : k < witness.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  change k < 14 at hk
  interval_cases k <;> change some _ = some g at hg <;> cases hg <;> decide

private def Outputs (x : Fin 6 → Bool) : Prop :=
  (witness.wires (List.ofFn x)).getD 17 false = (35180177727487 : ℕ).testBit (tableIndex x) ∧
  (witness.wires (List.ofFn x)).getD 19 false = (18446708892692955136 : ℕ).testBit (tableIndex x)

private theorem onBits (a b c d e f : Bool) : Outputs ![a, b, c, d, e, f] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    unfold Outputs <;> decide +kernel

private theorem outputs (x : Fin 6 → Bool) : Outputs x := by
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hx] using onBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_99189

theorem PEqualNP.Outside.L_meta_99189 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35180177727487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446708892692955136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99189.witness, PEqualNP.Outside.L_meta_99189.fan, by decide,
    PEqualNP.Outside.L_meta_99189.earlier, 17, 19, by decide, by decide, ?_, ?_⟩
  · exact fun x => (PEqualNP.Outside.L_meta_99189.outputs x).1
  · exact fun x => (PEqualNP.Outside.L_meta_99189.outputs x).2
