import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57660

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.not, [16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57660

theorem PEqualNP.Outside.L_meta_57660 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682539 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57660.circuit, PEqualNP.Outside.L_meta_57660.gates_ok, by decide, ?_⟩
  decide +kernel
