import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74926

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.not, [4]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.and, [12, 13]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.and, [14]⟩,
      ⟨GateOp.or, [6, 15]⟩,
      ⟨GateOp.and, [9, 11]⟩,
      ⟨GateOp.or, [0, 14]⟩,
      ⟨GateOp.and, [7, 10]⟩,
      ⟨GateOp.or, [7, 19]⟩,
      ⟨GateOp.or, [16, 20]⟩,
      ⟨GateOp.or, [18, 22]⟩,
      ⟨GateOp.not, [21]⟩,
      ⟨GateOp.and, [17, 24]⟩,
      ⟨GateOp.or, [23, 25]⟩]
    output := 26 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 17 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081068 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74926

theorem PEqualNP.Outside.L_meta_74926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081068 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74926.C, PEqualNP.Outside.L_meta_74926.fanInTwo_C, PEqualNP.Outside.L_meta_74926.readsBack_C, PEqualNP.Outside.L_meta_74926.size_C, PEqualNP.Outside.L_meta_74926.rep_C⟩
