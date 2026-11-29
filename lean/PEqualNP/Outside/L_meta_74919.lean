import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74919

private def witness74919 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [10, 2]⟩,
  ⟨.and, [11, 9]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.and, [13, 8]⟩,
  ⟨.or, [0, 4]⟩,
  ⟨.and, [15, 7]⟩,
  ⟨.or, [12, 14]⟩,
  ⟨.or, [17, 16]⟩,
  ⟨.not, [18]⟩], 19⟩

private theorem witness74919ReadsBack :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness74919 := by
  have finite : ∀ j : Fin 10,
      ((PEqualNP.MetaComplexity.NestedCover.gateAt witness74919 j.val).inputs.all
        (fun i => decide (i < 10 + j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (finite ⟨j, hj⟩) i hi)

private theorem witness74919FanIn : PEqualNP.MetaComplexity.FanInTwo witness74919 := by
  intro g hg
  simp only [witness74919, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_74919

open PEqualNP.Outside.L_meta_74919 in
theorem PEqualNP.Outside.L_meta_74919 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081059 (5 * i.val + j.val)) C) := by
  exact ⟨witness74919, witness74919FanIn, witness74919ReadsBack, by decide +kernel, by decide +kernel⟩
