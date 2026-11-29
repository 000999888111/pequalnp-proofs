import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75093

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [7, 11]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.or, [3, 14]⟩,
      ⟨GateOp.and, [10, 15]⟩,
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [5, 16]⟩,
      ⟨GateOp.not, [17]⟩,
      ⟨GateOp.and, [12, 19]⟩,
      ⟨GateOp.or, [18, 20]⟩,
      ⟨GateOp.or, [13, 21]⟩]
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

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006755 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75093

theorem PEqualNP.Outside.L_meta_75093 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006755 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75093.C, PEqualNP.Outside.L_meta_75093.fanInTwo_C, PEqualNP.Outside.L_meta_75093.readsBack_C, PEqualNP.Outside.L_meta_75093.size_C, PEqualNP.Outside.L_meta_75093.rep_C⟩
