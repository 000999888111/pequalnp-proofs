import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59028_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [0, 16]⟩], 17⟩

lemma fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59028_aux

theorem PEqualNP.Outside.L_meta_59028 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270666559 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨L_meta_59028_aux.circuit, L_meta_59028_aux.fanIn, by decide +kernel, by decide +kernel⟩
