import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55058

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 1]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55058

theorem PEqualNP.Outside.L_meta_55058 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165293 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55058.circuit, PEqualNP.Outside.L_meta_55058.gates_ok, by decide, ?_⟩
  decide +kernel
