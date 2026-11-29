import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74765

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [4, 6]⟩,
      ⟨GateOp.and, [3, 8]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [1, 7]⟩,
      ⟨GateOp.and, [0, 12]⟩,
      ⟨GateOp.and, [4, 9]⟩,
      ⟨GateOp.or, [7, 16]⟩,
      ⟨GateOp.not, [17]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.and, [9, 14]⟩,
      ⟨GateOp.and, [13, 18]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.or, [15, 20]⟩,
      ⟨GateOp.and, [19, 23]⟩,
      ⟨GateOp.or, [24, 25]⟩,
      ⟨GateOp.and, [19, 26]⟩,
      ⟨GateOp.not, [27]⟩]
    output := 28 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 19 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74765

theorem PEqualNP.Outside.L_meta_74765 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74765.C, PEqualNP.Outside.L_meta_74765.fanInTwo_C, PEqualNP.Outside.L_meta_74765.readsBack_C, PEqualNP.Outside.L_meta_74765.size_C, PEqualNP.Outside.L_meta_74765.rep_C⟩
