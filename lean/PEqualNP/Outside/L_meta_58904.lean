import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58904

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [4, 5]⟩
      , ⟨.not, [3]⟩
      , ⟨.and, [6, 0]⟩
      , ⟨.not, [0]⟩
      , ⟨.not, [8]⟩
      , ⟨.or, [7, 6]⟩
      , ⟨.not, [5]⟩
      , ⟨.and, [12, 2]⟩
      , ⟨.or, [1, 13]⟩
      , ⟨.and, [14, 11]⟩
      , ⟨.and, [15, 9]⟩
      , ⟨.or, [14, 11]⟩
      , ⟨.or, [16, 8]⟩
      , ⟨.not, [17]⟩
      , ⟨.or, [18, 19]⟩
      ]
    output := 20 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 15 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182584 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58904

theorem PEqualNP.Outside.L_meta_58904 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182584 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58904.wit, PEqualNP.Outside.L_meta_58904.wit_fanInTwo, PEqualNP.Outside.L_meta_58904.wit_size, PEqualNP.Outside.L_meta_58904.wit_eval⟩
