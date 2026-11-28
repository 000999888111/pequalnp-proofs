import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55078

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55078

theorem PEqualNP.Outside.L_meta_55078 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180531 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55078.circuit, PEqualNP.Outside.L_meta_55078.gates_ok, by decide, ?_⟩
  decide +kernel
