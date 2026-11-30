import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99045

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.and, [1, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [13]⟩], 14⟩

private theorem circuit_fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem circuit_ordered (k : ℕ) (g : Gate)
    (h : circuit.gates[k]? = some g) : ∀ a ∈ g.inputs, a < 6 + k := by
  have hk : k < 9 := by
    by_contra hge
    have hn : circuit.gates[k]? = none := List.getElem?_eq_none (by
      change 9 ≤ k
      omega)
    rw [hn] at h
    contradiction
  interval_cases k <;> simp [circuit] at h <;> subst g <;> simp

private theorem circuit_tables (x : Fin 6 → Bool) :
    (circuit.wires (List.ofFn x)).getD 14 false =
      (361756090227324927 : ℕ).testBit (tableIndex x) ∧
    (circuit.wires (List.ofFn x)).getD 11 false =
      (16927562879248009216 : ℕ).testBit (tableIndex x) := by
  suffices h : ∀ a b c d e f : Bool,
      (circuit.wires (List.ofFn ![a, b, c, d, e, f])).getD 14 false =
        (361756090227324927 : ℕ).testBit (tableIndex ![a, b, c, d, e, f]) ∧
      (circuit.wires (List.ofFn ![a, b, c, d, e, f])).getD 11 false =
        (16927562879248009216 : ℕ).testBit (tableIndex ![a, b, c, d, e, f]) by
    have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
      funext i
      fin_cases i <;> rfl
    simpa only [hx] using h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

end PEqualNP.Outside.L_meta_99045

theorem PEqualNP.Outside.L_meta_99045 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (361756090227324927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16927562879248009216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99045.circuit, PEqualNP.Outside.L_meta_99045.circuit_fanIn, by decide,
    PEqualNP.Outside.L_meta_99045.circuit_ordered, 14, 11, by decide, by decide, ?_, ?_⟩
  · intro x
    exact (PEqualNP.Outside.L_meta_99045.circuit_tables x).1
  · intro x
    exact (PEqualNP.Outside.L_meta_99045.circuit_tables x).2
