import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75257

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [0, 8]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.or, [3, 11]⟩,
      ⟨GateOp.or, [1, 8]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [2, 16]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.and, [15, 19]⟩,
      ⟨GateOp.or, [7, 16]⟩,
      ⟨GateOp.or, [17, 21]⟩,
      ⟨GateOp.or, [13, 22]⟩,
      ⟨GateOp.not, [23]⟩,
      ⟨GateOp.or, [20, 24]⟩]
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

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213927 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75257

theorem PEqualNP.Outside.L_meta_75257 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213927 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75257.C, PEqualNP.Outside.L_meta_75257.fanInTwo_C, PEqualNP.Outside.L_meta_75257.readsBack_C, PEqualNP.Outside.L_meta_75257.size_C, PEqualNP.Outside.L_meta_75257.rep_C⟩
