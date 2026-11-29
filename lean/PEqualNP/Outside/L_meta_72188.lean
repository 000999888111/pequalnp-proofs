import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72188

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [10, 2]⟩,
        ⟨GateOp.and, [8, 11]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.and, [7, 13]⟩,
        ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [9, 15]⟩,
        ⟨GateOp.or, [10, 3]⟩,
        ⟨GateOp.and, [6, 17]⟩,
        ⟨GateOp.or, [12, 14]⟩,
        ⟨GateOp.or, [19, 16]⟩,
        ⟨GateOp.or, [20, 18]⟩,
        ⟨GateOp.or, [21, 5]⟩ ]
    output := 22 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro i hi w hw
  simp only [C, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [C, gateAt] at hw <;> rcases hw with rfl | rfl <;> omega

theorem size_C : C.size ≤ 13 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656363 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_72188

theorem PEqualNP.Outside.L_meta_72188 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22656363 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72188.C,
   PEqualNP.Outside.L_meta_72188.fanInTwo_C,
   PEqualNP.Outside.L_meta_72188.readsBack_C,
   PEqualNP.Outside.L_meta_72188.size_C,
   PEqualNP.Outside.L_meta_72188.rep_C⟩
