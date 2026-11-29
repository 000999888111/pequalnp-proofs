import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57732

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [0, 1]⟩
      , ⟨.or, [2, 3]⟩
      , ⟨.or, [6, 7]⟩
      , ⟨.not, [8]⟩
      , ⟨.and, [5, 9]⟩
      , ⟨.and, [4, 8]⟩
      , ⟨.and, [6, 7]⟩
      , ⟨.and, [2, 3]⟩
      , ⟨.or, [10, 11]⟩
      , ⟨.or, [12, 13]⟩
      , ⟨.or, [14, 15]⟩
      , ⟨.not, [16]⟩ ]
    output := 17 }

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (279070883 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57732

theorem PEqualNP.Outside.L_meta_57732 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070883 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57732.wit, PEqualNP.Outside.L_meta_57732.wit_fanInTwo, by decide,
    PEqualNP.Outside.L_meta_57732.wit_eval⟩
