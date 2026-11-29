import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73829

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 4]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.and, [8, 12]⟩,
        ⟨GateOp.or, [2, 4]⟩,
        ⟨GateOp.and, [7, 14]⟩,
        ⟨GateOp.or, [12, 4]⟩,
        ⟨GateOp.and, [6, 16]⟩,
        ⟨GateOp.or, [11, 13]⟩,
        ⟨GateOp.or, [18, 15]⟩,
        ⟨GateOp.or, [19, 17]⟩,
        ⟨GateOp.or, [20, 5]⟩ ]
    output := 21 }

theorem monotone2_C : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro i hi w hw
  simp only [C, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [C, gateAt] at hw <;> rcases hw with rfl | rfl <;> omega

theorem size_C : C.size ≤ 12 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690017 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_73829

theorem PEqualNP.Outside.L_meta_73829 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690017 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73829.C,
   PEqualNP.Outside.L_meta_73829.monotone2_C,
   PEqualNP.Outside.L_meta_73829.readsBack_C,
   PEqualNP.Outside.L_meta_73829.size_C,
   PEqualNP.Outside.L_meta_73829.rep_C⟩
