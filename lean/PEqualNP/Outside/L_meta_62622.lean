import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_62622 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670787 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [0,3]⟩, ⟨.or, [5,6]⟩, ⟨.and, [10,11]⟩,
    ⟨.or, [1,2]⟩, ⟨.or, [13,3]⟩, ⟨.and, [14,7]⟩,
    ⟨.or, [12,15]⟩, ⟨.or, [5,8]⟩, ⟨.and, [4,17]⟩, ⟨.or, [16,18]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp [C, Set.mem_insert_iff, Set.mem_singleton_iff]
  · intro j hj
    exact (by decide +kernel : ∀ k : Fin C.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C k.val).inputs, i < 10 + k.val) ⟨j,hj⟩
  · decide +kernel
