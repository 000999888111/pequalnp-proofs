import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59037

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
   ⟨.and, [4, 6]⟩,
   ⟨.or, [5, 7]⟩,
   ⟨.or, [2, 8]⟩,
   ⟨.or, [1, 9]⟩,
   ⟨.not, [10]⟩,
   ⟨.or, [3, 4]⟩,
   ⟨.not, [12]⟩,
   ⟨.and, [2, 13]⟩,
   ⟨.or, [0, 1]⟩,
   ⟨.or, [3, 5]⟩,
   ⟨.and, [15, 16]⟩,
   ⟨.or, [14, 17]⟩,
   ⟨.or, [11, 18]⟩], 19⟩

lemma fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59037

theorem PEqualNP.Outside.L_meta_59037 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270682925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨L_meta_59037.circuit, L_meta_59037.fanIn, by decide +kernel, by decide +kernel⟩
