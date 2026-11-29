import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58705

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def network : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.not, [17]⟩], 18⟩

lemma fan : FanInTwo network := by
  intro g hg
  simp only [network, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58705

theorem PEqualNP.Outside.L_meta_58705 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649505 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58705.network, PEqualNP.Outside.L_meta_58705.fan, by decide +kernel, by decide +kernel⟩
