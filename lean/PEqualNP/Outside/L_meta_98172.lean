import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_98172

def W : Circuit :=
  { gates := [⟨GateOp.and, [1, 2]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [9, 10]⟩,
      ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [8, 12]⟩], output := 13 }

end PEqualNP.Outside.L_meta_98172

theorem PEqualNP.Outside.L_meta_98172 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 17215830820326006976 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0)) := by
  refine ⟨PEqualNP.Outside.L_meta_98172.W, 8, ?_, by decide, ?_, by decide, ⟨{0, 1, 2, 5, 6, 7, 8}, by simp, ?_⟩, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_98172.W] at hg
    rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h | h | h | h | h | h | h <;> subst h <;>
      simp [PEqualNP.Outside.L_meta_98172.W]
  · decide +kernel
