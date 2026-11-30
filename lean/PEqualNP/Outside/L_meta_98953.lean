import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98953

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 8]⟩,
    ⟨.and, [7, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩,
    ⟨.or, [3, 5]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [14, 9]⟩,
    ⟨.or, [0, 2]⟩, ⟨.or, [16, 15]⟩], 17⟩

private theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

private theorem earlier (k : ℕ) (g : Gate) (hg : witness.gates[k]? = some g) :
    ∀ a ∈ g.inputs, a < 6 + k := by
  have hk : k < witness.gates.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hg
    cases hg
  change k < 12 at hk
  interval_cases k <;>
    simp [witness] at hg <;> subst g <;> intro a ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

private def Outputs (x : Fin 6 → Bool) : Prop :=
  (witness.wires (List.ofFn x)).getD 12 false = (4035014157609697279 : ℕ).testBit (tableIndex x) ∧
  (witness.wires (List.ofFn x)).getD 17 false = (18446461494925917946 : ℕ).testBit (tableIndex x)

private theorem onBits (a b c d e f : Bool) : Outputs ![a, b, c, d, e, f] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    unfold Outputs <;> decide +kernel

private theorem outputs (x : Fin 6 → Bool) : Outputs x := by
  have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hx] using onBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_98953

theorem PEqualNP.Outside.L_meta_98953 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4035014157609697279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446461494925917946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98953.witness, PEqualNP.Outside.L_meta_98953.fan, by decide, PEqualNP.Outside.L_meta_98953.earlier,
    12, 17, by decide, by decide, ?_, ?_⟩
  · exact fun x => (PEqualNP.Outside.L_meta_98953.outputs x).1
  · exact fun x => (PEqualNP.Outside.L_meta_98953.outputs x).2
