import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55047

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55047

theorem PEqualNP.Outside.L_meta_55047 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164526 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55047.circuit, PEqualNP.Outside.L_meta_55047.gates_ok, by decide, ?_⟩
  decide +kernel
