import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57593

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [1, 2]⟩
      , ⟨.or, [6, 3]⟩
      , ⟨.or, [7, 5]⟩
      , ⟨.and, [0, 8]⟩
      , ⟨.or, [0, 5]⟩
      , ⟨.and, [4, 7]⟩
      , ⟨.and, [2, 3]⟩
      , ⟨.or, [11, 12]⟩
      , ⟨.or, [10, 13]⟩
      , ⟨.not, [14]⟩
      , ⟨.or, [9, 15]⟩ ]
    output := 16 }

private theorem wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (270549934 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_57593

theorem PEqualNP.Outside.L_meta_57593 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549934 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57593.wit, PEqualNP.Outside.L_meta_57593.wit_fanInTwo, by decide,
    PEqualNP.Outside.L_meta_57593.wit_eval⟩
