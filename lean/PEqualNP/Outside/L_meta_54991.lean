import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54991

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.not, [15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54991

theorem PEqualNP.Outside.L_meta_54991 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114841 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54991.circuit, PEqualNP.Outside.L_meta_54991.gates_ok, by decide, ?_⟩
  decide +kernel
