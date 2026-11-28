import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58724

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 3]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [2, 14]⟩,
    ⟨.or, [3, 4]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [10, 18]⟩], 19⟩

lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270682927 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58724

open PEqualNP.Outside.L_meta_58724 in
theorem PEqualNP.Outside.L_meta_58724 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682927 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨witness, ?_, by decide, witness_eval⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp
