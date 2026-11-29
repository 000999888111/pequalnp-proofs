import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74710

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [4, 7]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.not, [10]⟩,
      ⟨GateOp.and, [12, 13]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [8, 11]⟩,
      ⟨GateOp.and, [14, 16]⟩,
      ⟨GateOp.and, [11, 15]⟩,
      ⟨GateOp.not, [19]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.and, [20, 21]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.and, [10, 23]⟩,
      ⟨GateOp.or, [22, 24]⟩]
    output := 25 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 16 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74710

theorem PEqualNP.Outside.L_meta_74710 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74710.C, PEqualNP.Outside.L_meta_74710.fanInTwo_C, PEqualNP.Outside.L_meta_74710.readsBack_C, PEqualNP.Outside.L_meta_74710.size_C, PEqualNP.Outside.L_meta_74710.rep_C⟩
