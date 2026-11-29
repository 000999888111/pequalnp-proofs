import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70004

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [11, 3]⟩,
        ⟨GateOp.and, [7, 12]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [14, 4]⟩,
        ⟨GateOp.and, [5, 15]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.or, [14, 2]⟩,
        ⟨GateOp.and, [6, 18]⟩,
        ⟨GateOp.or, [17, 19]⟩,
        ⟨GateOp.or, [20, 16]⟩ ]
    output := 21 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro i hi w hw
  simp only [C, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [C, gateAt] at hw <;> rcases hw with rfl | rfl <;> omega

theorem size_C : C.size ≤ 12 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_70004

theorem PEqualNP.Outside.L_meta_70004 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_70004.C,
   PEqualNP.Outside.L_meta_70004.fanInTwo_C,
   PEqualNP.Outside.L_meta_70004.readsBack_C,
   PEqualNP.Outside.L_meta_70004.size_C,
   PEqualNP.Outside.L_meta_70004.rep_C⟩
