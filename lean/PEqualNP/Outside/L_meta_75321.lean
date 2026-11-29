import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75321

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.and, [1, 9]⟩,
      ⟨GateOp.and, [2, 13]⟩,
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [9, 14]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.or, [15, 17]⟩,
      ⟨GateOp.or, [0, 18]⟩,
      ⟨GateOp.and, [19, 21]⟩,
      ⟨GateOp.or, [16, 22]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.or, [20, 23]⟩,
      ⟨GateOp.not, [25]⟩,
      ⟨GateOp.and, [24, 26]⟩]
    output := 27 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 18 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414637 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75321

theorem PEqualNP.Outside.L_meta_75321 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414637 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75321.C, PEqualNP.Outside.L_meta_75321.fanInTwo_C, PEqualNP.Outside.L_meta_75321.readsBack_C, PEqualNP.Outside.L_meta_75321.size_C, PEqualNP.Outside.L_meta_75321.rep_C⟩
