import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98154

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 11]⟩,
      ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩
    ],
    output := 13 }

theorem mono : PEqualNP.MetaComplexity.Monotone2 ckt := by
  intro gate membership
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem closed : ∀ w ∈ ([0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] : List ℕ), (w < 6 → w ≠ 3) ∧
    (6 ≤ w → ∀ g ∈ ckt.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ ([0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] : List ℕ)) := by
  decide

end PEqualNP.Outside.L_meta_98154

theorem PEqualNP.Outside.L_meta_98154 : (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12144132869647802496 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12144132869647802496 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0))) := by
  refine ⟨PEqualNP.Outside.L_meta_98154.ckt, 12, PEqualNP.Outside.L_meta_98154.mono, by decide, ?_, by decide,
    ⟨{w | w ∈ ([0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] : List ℕ)}, ?_, PEqualNP.Outside.L_meta_98154.closed⟩, ?_⟩
  · decide +kernel
  · change 12 ∈ ([0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] : List ℕ)
    decide
  · decide +kernel
