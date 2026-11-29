import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74889

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.not, [2]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [6, 11]⟩,
      ⟨GateOp.and, [0, 13]⟩,
      ⟨GateOp.and, [8, 10]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.or, [4, 16]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [9, 17]⟩,
      ⟨GateOp.or, [11, 18]⟩,
      ⟨GateOp.not, [19]⟩,
      ⟨GateOp.or, [12, 20]⟩,
      ⟨GateOp.not, [22]⟩,
      ⟨GateOp.or, [21, 23]⟩]
    output := 24 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 15 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080805 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74889

theorem PEqualNP.Outside.L_meta_74889 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080805 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74889.C, PEqualNP.Outside.L_meta_74889.fanInTwo_C, PEqualNP.Outside.L_meta_74889.readsBack_C, PEqualNP.Outside.L_meta_74889.size_C, PEqualNP.Outside.L_meta_74889.rep_C⟩
