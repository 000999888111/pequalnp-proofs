import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58277

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.not, [17]⟩], 18⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58277

theorem PEqualNP.Outside.L_meta_58277 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682803 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58277.circuit, PEqualNP.Outside.L_meta_58277.gates_ok, by decide, ?_⟩
  decide +kernel
