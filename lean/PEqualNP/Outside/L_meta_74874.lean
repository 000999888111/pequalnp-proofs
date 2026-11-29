import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74874

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [3, 8]⟩,
      ⟨GateOp.or, [4, 7]⟩,
      ⟨GateOp.or, [2, 9]⟩,
      ⟨GateOp.and, [10, 12]⟩,
      ⟨GateOp.or, [6, 13]⟩,
      ⟨GateOp.or, [5, 14]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.and, [11, 16]⟩,
      ⟨GateOp.or, [15, 17]⟩]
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

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080675 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_74874

theorem PEqualNP.Outside.L_meta_74874 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080675 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74874.C, PEqualNP.Outside.L_meta_74874.fanInTwo_C, PEqualNP.Outside.L_meta_74874.readsBack_C, PEqualNP.Outside.L_meta_74874.size_C, PEqualNP.Outside.L_meta_74874.rep_C⟩
