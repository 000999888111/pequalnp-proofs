import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75060

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.not, [8]⟩,
      ⟨GateOp.or, [3, 10]⟩,
      ⟨GateOp.or, [4, 11]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.or, [4, 13]⟩,
      ⟨GateOp.and, [12, 14]⟩,
      ⟨GateOp.and, [3, 7]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.and, [15, 17]⟩]
    output := 18 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 9 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873703 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75060

theorem PEqualNP.Outside.L_meta_75060 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873703 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_75060.C, PEqualNP.Outside.L_meta_75060.fanInTwo_C, PEqualNP.Outside.L_meta_75060.readsBack_C, PEqualNP.Outside.L_meta_75060.size_C, PEqualNP.Outside.L_meta_75060.rep_C⟩
