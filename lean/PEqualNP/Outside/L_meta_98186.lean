import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98186
open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.and, [3, 0]⟩,
      ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.and, [9, 1]⟩,
      ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [10, 12]⟩], output := 13 }

end PEqualNP.Outside.L_meta_98186

theorem PEqualNP.Outside.L_meta_98186 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 16927037313765665472 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 5) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 16927037313765665472 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 5 then 2 ^ j.val else 0)) := by
  refine ⟨PEqualNP.Outside.L_meta_98186.C, 12, ?_, by decide, by decide, by decide,
    ⟨{0, 1, 2, 3, 4, 7, 8, 9, 11, 12}, by simp, ?_⟩, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98186.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [PEqualNP.Outside.L_meta_98186.C]
