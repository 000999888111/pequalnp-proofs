import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58175

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58175

theorem PEqualNP.Outside.L_meta_58175 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491449 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58175.circuit, PEqualNP.Outside.L_meta_58175.gates_ok, by decide, ?_⟩
  decide +kernel
