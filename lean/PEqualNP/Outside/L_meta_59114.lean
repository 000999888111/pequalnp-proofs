import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59114

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 9]⟩,
    ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.not, [18]⟩, ⟨.and, [13, 19]⟩,
    ⟨.and, [10, 20]⟩], 21⟩

lemma witness_eval : ∀ i j : Fin 6,
    witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2180899 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_59114

open PEqualNP.Outside.L_meta_59114 in
theorem PEqualNP.Outside.L_meta_59114 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180899 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨witness, ?_, by decide, witness_eval⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp
