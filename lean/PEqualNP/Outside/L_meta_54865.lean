import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54865

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [13, 14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54865

theorem PEqualNP.Outside.L_meta_54865 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (16945 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54865.circuit, PEqualNP.Outside.L_meta_54865.gates_ok, by decide, ?_⟩
  decide +kernel
