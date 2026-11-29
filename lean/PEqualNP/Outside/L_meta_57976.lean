import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57976

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [8, 17]⟩], 18⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57976

theorem PEqualNP.Outside.L_meta_57976 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181553 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57976.circuit, PEqualNP.Outside.L_meta_57976.gates_ok, by decide, ?_⟩
  decide +kernel
