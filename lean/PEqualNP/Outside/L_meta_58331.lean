import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58331_aux
open PEqualNP.CircuitLowerBounds

-- Reject the three classes of nonedges. The first two tests share the wire for vertices 0 and 4.
def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58331_aux

theorem PEqualNP.Outside.L_meta_58331 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910779 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_58331_aux.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_58331_aux.circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
