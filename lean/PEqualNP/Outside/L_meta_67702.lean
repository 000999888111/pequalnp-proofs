import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67702

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [19, 11]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.and, [2, 17]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.and, [5, 20]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩,
    ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_67702

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_67702 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40404383342 (6 * i.val + j.val)) C) := by
  let C := PEqualNP.Outside.L_meta_67702.witness
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.Outside.L_meta_67702.witness, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have ordered : ∀ k : Fin 20,
        (PEqualNP.MetaComplexity.NestedCover.gateAt C k.val).inputs.all
          (fun w => decide (w < 12 + k.val)) = true := by
      decide +revert
    have bound : j < 20 := hj
    exact of_decide_eq_true (List.all_eq_true.mp (ordered ⟨j, bound⟩) i hi)
  · decide +revert
  · decide +revert
