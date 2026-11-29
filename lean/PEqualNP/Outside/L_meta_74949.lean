import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74949

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.and, [6, 12]⟩,
      ⟨GateOp.and, [5, 10]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.and, [2, 6]⟩,
      ⟨GateOp.or, [3, 11]⟩,
      ⟨GateOp.and, [7, 17]⟩,
      ⟨GateOp.or, [13, 16]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.or, [19, 20]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.and, [1, 15]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.and, [8, 23]⟩,
      ⟨GateOp.or, [14, 18]⟩,
      ⟨GateOp.or, [24, 26]⟩,
      ⟨GateOp.or, [25, 27]⟩,
      ⟨GateOp.not, [28]⟩]
    output := 29 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 20 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30238447 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74949

theorem PEqualNP.Outside.L_meta_74949 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30238447 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74949.C, PEqualNP.Outside.L_meta_74949.fanInTwo_C, PEqualNP.Outside.L_meta_74949.readsBack_C, PEqualNP.Outside.L_meta_74949.size_C, PEqualNP.Outside.L_meta_74949.rep_C⟩
