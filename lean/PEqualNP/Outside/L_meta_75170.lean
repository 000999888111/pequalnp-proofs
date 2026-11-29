import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75170

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.not, [0]⟩,
      ⟨GateOp.and, [10, 11]⟩,
      ⟨GateOp.and, [1, 9]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.or, [7, 12]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.or, [6, 16]⟩,
      ⟨GateOp.and, [17, 18]⟩,
      ⟨GateOp.or, [5, 19]⟩]
    output := 20 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 11 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080807 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75170

theorem PEqualNP.Outside.L_meta_75170 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33080807 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75170.C, PEqualNP.Outside.L_meta_75170.fanInTwo_C, PEqualNP.Outside.L_meta_75170.readsBack_C, PEqualNP.Outside.L_meta_75170.size_C, PEqualNP.Outside.L_meta_75170.rep_C⟩
