import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54967

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54967

theorem PEqualNP.Outside.L_meta_54967 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (117434 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54967.circuit, PEqualNP.Outside.L_meta_54967.gates_ok, by decide, ?_⟩
  decide +kernel
