import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58707

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58707

theorem PEqualNP.Outside.L_meta_58707 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649774 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58707.circuit, PEqualNP.Outside.L_meta_58707.gates_ok, by decide, ?_⟩
  decide +kernel
