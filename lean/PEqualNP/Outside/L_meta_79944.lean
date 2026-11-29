import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79944

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.and, [5, 8]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.and, [14, 16]⟩,
      ⟨GateOp.and, [7, 12]⟩,
      ⟨GateOp.or, [1, 18]⟩,
      ⟨GateOp.or, [6, 16]⟩,
      ⟨GateOp.and, [3, 11]⟩,
      ⟨GateOp.or, [20, 21]⟩,
      ⟨GateOp.or, [14, 22]⟩,
      ⟨GateOp.and, [9, 12]⟩,
      ⟨GateOp.or, [4, 17]⟩,
      ⟨GateOp.or, [13, 19]⟩,
      ⟨GateOp.and, [15, 16]⟩,
      ⟨GateOp.and, [23, 26]⟩,
      ⟨GateOp.or, [27, 28]⟩,
      ⟨GateOp.or, [24, 29]⟩,
      ⟨GateOp.or, [25, 30]⟩]
    output := 31 }

theorem monotone2_C : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 12 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 20 := by decide

theorem rep_C : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16103810524 (6 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_79944

theorem PEqualNP.Outside.L_meta_79944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16103810524 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_79944.C, PEqualNP.Outside.L_meta_79944.monotone2_C, PEqualNP.Outside.L_meta_79944.readsBack_C, PEqualNP.Outside.L_meta_79944.size_C, PEqualNP.Outside.L_meta_79944.rep_C⟩
