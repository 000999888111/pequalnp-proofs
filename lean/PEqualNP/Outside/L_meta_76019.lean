import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76019_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [7, 11]⟩,
      ⟨GateOp.or, [6, 13]⟩,
      ⟨GateOp.and, [12, 14]⟩,
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [1, 16]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.and, [17, 18]⟩,
      ⟨GateOp.or, [15, 19]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.or, [6, 21]⟩,
      ⟨GateOp.and, [0, 22]⟩,
      ⟨GateOp.or, [20, 23]⟩,
      ⟨GateOp.and, [2, 13]⟩,
      ⟨GateOp.or, [24, 25]⟩,
      ⟨GateOp.and, [1, 11]⟩,
      ⟨GateOp.or, [26, 27]⟩
    ]
    output := 28 }

theorem witness_ok :
    Monotone2 C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 ∧
    C0.size ≤ 18 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22071438617 (6 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_76019_aux

theorem PEqualNP.Outside.L_meta_76019 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22071438617 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_76019_aux.C0, PEqualNP.Outside.L_meta_76019_aux.witness_ok⟩
