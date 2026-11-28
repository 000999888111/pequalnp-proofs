import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59053

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def network : Circuit :=
  ⟨[⟨.or, [5, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [14, 4]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

lemma fan : FanInTwo network := by
  intro g hg
  simp only [network, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide +kernel⟩

end PEqualNP.Outside.L_meta_59053

theorem PEqualNP.Outside.L_meta_59053 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270716346 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_59053.network, PEqualNP.Outside.L_meta_59053.fan, by decide +kernel, by decide +kernel⟩
