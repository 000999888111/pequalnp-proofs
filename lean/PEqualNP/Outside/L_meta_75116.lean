import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75116

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.not, [5]⟩,
      ⟨GateOp.and, [11, 12]⟩,
      ⟨GateOp.or, [9, 13]⟩,
      ⟨GateOp.not, [14]⟩,
      ⟨GateOp.and, [8, 13]⟩,
      ⟨GateOp.and, [16]⟩,
      ⟨GateOp.or, [4, 15]⟩,
      ⟨GateOp.and, [10, 15]⟩,
      ⟨GateOp.not, [14]⟩]
    output := 18 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 11 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012961 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75116

theorem PEqualNP.Outside.L_meta_75116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012961 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75116.C, PEqualNP.Outside.L_meta_75116.fanInTwo_C, PEqualNP.Outside.L_meta_75116.readsBack_C, PEqualNP.Outside.L_meta_75116.size_C, PEqualNP.Outside.L_meta_75116.rep_C⟩
