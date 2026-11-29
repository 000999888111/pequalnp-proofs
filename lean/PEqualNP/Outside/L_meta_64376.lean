import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64376

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

-- Columns 0 and 1 share the OR of rows 2 and 3 (wire 10).
private def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 5]⟩,
    ⟨.or, [10, 1]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 1]⟩,
    ⟨.or, [15, 2]⟩, ⟨.and, [16, 7]⟩, ⟨.and, [3, 8]⟩,
    ⟨.and, [4, 9]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [20, 17]⟩,
    ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], 23⟩

private theorem mono : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem back : NestedCover.ReadsBack 10 circuit := by
  have h : ∀ j : Fin 14, (NestedCover.gateAt circuit j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_64376

theorem PEqualNP.Outside.L_meta_64376 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193604 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64376.circuit, PEqualNP.Outside.L_meta_64376.mono,
    PEqualNP.Outside.L_meta_64376.back, by decide, by decide⟩
