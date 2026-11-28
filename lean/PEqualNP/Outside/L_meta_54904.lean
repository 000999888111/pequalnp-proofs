import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54904

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 12]⟩,
    ⟨.not, [13]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [8, 15]⟩], 16⟩

theorem mono : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl), by decide⟩

end PEqualNP.Outside.L_meta_54904

open PEqualNP.Outside.L_meta_54904 in
set_option maxRecDepth 4000 in
theorem PEqualNP.Outside.L_meta_54904 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (49809 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, mono, by decide, by decide +kernel⟩
