import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54733

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.not, [14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54733

theorem PEqualNP.Outside.L_meta_54733 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585277 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54733.circuit, PEqualNP.Outside.L_meta_54733.gates_ok, by decide, ?_⟩
  decide +kernel
