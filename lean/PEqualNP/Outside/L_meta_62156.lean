import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62156

open PEqualNP.MetaComplexity.NestedCover

private def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [2, 4]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.and, [12, 13]⟩,
  ⟨.and, [3, 10]⟩,
  ⟨.or, [0, 2]⟩,
  ⟨.and, [16, 6]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.and, [1, 18]⟩,
  ⟨.or, [7, 9]⟩,
  ⟨.or, [20, 8]⟩,
  ⟨.and, [5, 21]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.or, [23, 17]⟩,
  ⟨.or, [24, 19]⟩,
  ⟨.or, [25, 22]⟩], 26⟩

private theorem boundedReads :
    ∀ j : Fin 15, ((gateAt witness j.val).inputs.all
      (fun i => decide (i < 12 + j.val))) = true := by
  decide +kernel

private theorem witnessReadsBack : ReadsBack 12 witness := by
  intro j hj i hi
  have h : j < 15 := hj
  have hi' := List.all_eq_true.mp (boundedReads ⟨j, h⟩) i hi
  exact of_decide_eq_true hi'

private theorem witnessMonotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62156

open PEqualNP.Outside.L_meta_62156 in
theorem PEqualNP.Outside.L_meta_62156 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15372212481 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide +kernel, by decide +kernel⟩
