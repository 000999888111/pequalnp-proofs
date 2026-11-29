import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75119

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.not, [4]⟩,
      ⟨GateOp.and, [0, 4]⟩,
      ⟨GateOp.and, [8, 11]⟩,
      ⟨GateOp.and, [9, 12]⟩,
      ⟨GateOp.or, [14, 15]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.or, [16, 17]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.and, [19]⟩]
    output := 20 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 11 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012963 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75119

theorem PEqualNP.Outside.L_meta_75119 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012963 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75119.C, PEqualNP.Outside.L_meta_75119.fanInTwo_C, PEqualNP.Outside.L_meta_75119.readsBack_C, PEqualNP.Outside.L_meta_75119.size_C, PEqualNP.Outside.L_meta_75119.rep_C⟩
