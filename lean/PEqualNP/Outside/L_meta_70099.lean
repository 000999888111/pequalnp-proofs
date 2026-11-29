import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70099

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit where
  gates := [
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [16, 17]⟩]
  output := 18

private theorem witness_fanIn : FanInTwo witness := by
  simp [FanInTwo, witness, List.forall_mem_cons]

private theorem witness_readsBack : NestedCover.ReadsBack 10 witness := by
  intro j hj
  change j < 9 at hj
  interval_cases j <;> simp [NestedCover.gateAt, witness, List.forall_mem_cons]

end PEqualNP.Outside.L_meta_70099

theorem PEqualNP.Outside.L_meta_70099 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741538 (5 * i.val + j.val)) C := by
  open PEqualNP.Outside.L_meta_70099 in
  exact ⟨witness, witness_fanIn, witness_readsBack, by decide, by decide +kernel⟩
