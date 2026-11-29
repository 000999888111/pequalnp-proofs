import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75114

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [3, 10]⟩,
      ⟨GateOp.and, [1, 7]⟩,
      ⟨GateOp.or, [8, 10]⟩,
      ⟨GateOp.or, [11, 12]⟩,
      ⟨GateOp.or, [2, 14]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.or, [13, 17]⟩,
      ⟨GateOp.and, [18, 19]⟩]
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

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012899 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75114

theorem PEqualNP.Outside.L_meta_75114 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012899 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75114.C, PEqualNP.Outside.L_meta_75114.fanInTwo_C, PEqualNP.Outside.L_meta_75114.readsBack_C, PEqualNP.Outside.L_meta_75114.size_C, PEqualNP.Outside.L_meta_75114.rep_C⟩
