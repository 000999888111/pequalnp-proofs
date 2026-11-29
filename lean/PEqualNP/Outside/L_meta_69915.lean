import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_69915 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8659168 (5 * i.val + j.val)) C) := by
  let C : Circuit :=
    { gates :=
        [ ⟨.and, [8, 1]⟩
        , ⟨.or,  [8, 1]⟩
        , ⟨.or,  [9, 0]⟩
        , ⟨.or,  [10, 12]⟩
        , ⟨.not, [13]⟩
        , ⟨.and, [14, 11]⟩ ]
      output := 15 }
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp only [C, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have hj6 : j < 6 := hj
    interval_cases j <;> simp [gateAt, C] at hi <;> omega
