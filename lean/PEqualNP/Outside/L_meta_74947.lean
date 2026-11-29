import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74947

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [9, 10]⟩,
      ⟨GateOp.or, [4, 6]⟩,
      ⟨GateOp.and, [8, 10]⟩,
      ⟨GateOp.or, [12, 13]⟩,
      ⟨GateOp.and, [7, 14]⟩,
      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.or, [11, 15]⟩,
      ⟨GateOp.or, [11, 15]⟩,
      ⟨GateOp.not, [17]⟩,
      ⟨GateOp.or, [16, 18]⟩,
      ⟨GateOp.or, [14, 20]⟩,
      ⟨GateOp.and, [19, 21]⟩]
    output := 22 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 13 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29089263 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74947

theorem PEqualNP.Outside.L_meta_74947 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29089263 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74947.C, PEqualNP.Outside.L_meta_74947.fanInTwo_C, PEqualNP.Outside.L_meta_74947.readsBack_C, PEqualNP.Outside.L_meta_74947.size_C, PEqualNP.Outside.L_meta_74947.rep_C⟩
