import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72062

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [4, 10]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.or, [12, 7]⟩,
        ⟨GateOp.or, [13, 8]⟩,
        ⟨GateOp.and, [2, 14]⟩,
        ⟨GateOp.or, [12, 9]⟩,
        ⟨GateOp.and, [3, 16]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.and, [1, 18]⟩,
        ⟨GateOp.or, [5, 7]⟩,
        ⟨GateOp.and, [0, 20]⟩,
        ⟨GateOp.or, [11, 15]⟩,
        ⟨GateOp.or, [22, 17]⟩,
        ⟨GateOp.or, [23, 19]⟩,
        ⟨GateOp.or, [24, 21]⟩ ]
    output := 25 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro i hi w hw
  simp only [C, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [C, gateAt] at hw <;> rcases hw with rfl | rfl <;> omega

theorem size_C : C.size ≤ 16 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609669 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_72062

theorem PEqualNP.Outside.L_meta_72062 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609669 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72062.C,
   PEqualNP.Outside.L_meta_72062.fanInTwo_C,
   PEqualNP.Outside.L_meta_72062.readsBack_C,
   PEqualNP.Outside.L_meta_72062.size_C,
   PEqualNP.Outside.L_meta_72062.rep_C⟩
