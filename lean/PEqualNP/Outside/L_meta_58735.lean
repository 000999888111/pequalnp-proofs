import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58735

private def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  { gates :=
      [ ⟨.or, [2, 0]⟩
      , ⟨.or, [3, 5]⟩
      , ⟨.and, [6, 7]⟩
      , ⟨.and, [6, 5]⟩
      , ⟨.and, [4, 3]⟩
      , ⟨.or, [10, 5]⟩
      , ⟨.or, [2, 11]⟩
      , ⟨.or, [8, 1]⟩
      , ⟨.not, [13]⟩
      , ⟨.or, [3, 0]⟩
      , ⟨.and, [14, 12]⟩
      , ⟨.and, [15, 1]⟩
      , ⟨.or, [17, 16]⟩
      , ⟨.not, [18]⟩
      ]
    output := 19 }

private lemma wit_fanInTwo : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma wit_size : wit.size ≤ 14 := by decide

private lemma wit_eval : ∀ i j : Fin 6, wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699961 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58735

theorem PEqualNP.Outside.L_meta_58735 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699961 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58735.wit, PEqualNP.Outside.L_meta_58735.wit_fanInTwo, PEqualNP.Outside.L_meta_58735.wit_size, PEqualNP.Outside.L_meta_58735.wit_eval⟩
