import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54984

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [12, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54984

theorem PEqualNP.Outside.L_meta_54984 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114727 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54984.circuit, PEqualNP.Outside.L_meta_54984.gates_ok, by decide, ?_⟩
  decide +kernel
