import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72711

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.and, [12, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [17, 14]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 16]⟩], 20⟩

end PEqualNP.Outside.L_meta_72711

open PEqualNP.Outside.L_meta_72711 in
theorem PEqualNP.Outside.L_meta_72711 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561057 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
