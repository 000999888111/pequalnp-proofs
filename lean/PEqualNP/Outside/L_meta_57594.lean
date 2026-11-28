import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57594

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [0, 5]⟩
      , ⟨.or, [1, 2]⟩
      , ⟨.or, [7, 3]⟩
      , ⟨.and, [4, 8]⟩
      , ⟨.and, [2, 3]⟩
      , ⟨.or, [9, 10]⟩
      , ⟨.or, [6, 11]⟩
      , ⟨.not, [12]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.and, [0, 14]⟩
      , ⟨.or, [13, 15]⟩ ]
    output := 16 }

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270549936 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57594

theorem PEqualNP.Outside.L_meta_57594 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549936 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57594.wit, PEqualNP.Outside.L_meta_57594.wit_fanInTwo, by decide,
    PEqualNP.Outside.L_meta_57594.wit_eval⟩
