import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75142

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [3, 9]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.and, [8, 13]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.and, [0, 11]⟩,
      ⟨GateOp.or, [10, 15]⟩,
      ⟨GateOp.or, [16, 17]⟩,
      ⟨GateOp.or, [3]⟩]
    output := 18 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 10 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072423 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75142

theorem PEqualNP.Outside.L_meta_75142 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072423 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75142.C, PEqualNP.Outside.L_meta_75142.fanInTwo_C, PEqualNP.Outside.L_meta_75142.readsBack_C, PEqualNP.Outside.L_meta_75142.size_C, PEqualNP.Outside.L_meta_75142.rep_C⟩
