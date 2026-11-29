import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74824

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.or, [4, 9]⟩,
      ⟨GateOp.or, [7, 11]⟩,
      ⟨GateOp.and, [12, 13]⟩,
      ⟨GateOp.or, [5, 12]⟩,
      ⟨GateOp.or, [10, 14]⟩,
      ⟨GateOp.or, [0, 13]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.or, [15, 17]⟩,
      ⟨GateOp.and, [19, 20]⟩,
      ⟨GateOp.and, [18, 21]⟩]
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

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26992111 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74824

theorem PEqualNP.Outside.L_meta_74824 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26992111 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74824.C, PEqualNP.Outside.L_meta_74824.fanInTwo_C, PEqualNP.Outside.L_meta_74824.readsBack_C, PEqualNP.Outside.L_meta_74824.size_C, PEqualNP.Outside.L_meta_74824.rep_C⟩
