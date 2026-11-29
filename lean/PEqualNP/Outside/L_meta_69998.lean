import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69998_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.and, [10, 11]⟩,
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.and, [4, 13]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [6, 16]⟩,
      ⟨GateOp.or, [15, 17]⟩,
      ⟨GateOp.and, [3, 5]⟩,
      ⟨GateOp.or, [18, 19]⟩
    ]
    output := 20 }

theorem witness_ok :
    FanInTwo C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 ∧
    C0.size ≤ 11 ∧
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672770 (5 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_69998_aux

theorem PEqualNP.Outside.L_meta_69998 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672770 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_69998_aux.C0, PEqualNP.Outside.L_meta_69998_aux.witness_ok⟩
