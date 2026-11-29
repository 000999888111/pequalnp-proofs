import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67132

open PEqualNP.MetaComplexity.NestedCover

private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [2, 10]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.or, [4, 11]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.or, [15, 6]⟩,
  ⟨.and, [12, 16]⟩,
  ⟨.and, [13, 14]⟩,
  ⟨.or, [17, 18]⟩,
  ⟨.or, [0, 8]⟩,
  ⟨.or, [13, 9]⟩,
  ⟨.and, [20, 21]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.or, [23, 9]⟩,
  ⟨.and, [3, 24]⟩,
  ⟨.or, [19, 22]⟩,
  ⟨.or, [26, 25]⟩,
  ⟨.or, [27, 5]⟩], 28⟩

private theorem boundedReads :
    ∀ j : Fin 17, ((gateAt witness j.val).inputs.all
      (fun i => decide (i < 12 + j.val))) = true := by
  decide +kernel

private theorem witnessReadsBack : ReadsBack 12 witness := by
  intro j hj i hi
  have h : j < 17 := hj
  have hi' := List.all_eq_true.mp (boundedReads ⟨j, h⟩) i hi
  exact of_decide_eq_true hi'

private theorem witnessMonotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_67132

open PEqualNP.Outside.L_meta_67132 in
theorem PEqualNP.Outside.L_meta_67132 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67951279370 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide +kernel, by decide +kernel⟩
