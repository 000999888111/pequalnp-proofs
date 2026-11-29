import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72939_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [5, 9]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [1, 11]⟩,
      ⟨GateOp.and, [10, 12]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [6, 14]⟩,
      ⟨GateOp.or, [5, 15]⟩,
      ⟨GateOp.and, [0, 16]⟩,
      ⟨GateOp.or, [13, 17]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.and, [4, 20]⟩,
      ⟨GateOp.or, [19, 21]⟩,
      ⟨GateOp.or, [18, 22]⟩
    ]
    output := 23 }

theorem witness_ok :
    Monotone2 C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 ∧
    C0.size ≤ 14 ∧
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612079 (5 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72939_aux

theorem PEqualNP.Outside.L_meta_72939 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612079 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_72939_aux.C0, PEqualNP.Outside.L_meta_72939_aux.witness_ok⟩
