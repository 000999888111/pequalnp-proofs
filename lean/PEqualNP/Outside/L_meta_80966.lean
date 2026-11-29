import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80966
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [14, 8]⟩,
    ⟨.or, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [7, 9]⟩,
    ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [5, 22]⟩,
    ⟨.or, [13, 15]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩], 27⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_80966

theorem PEqualNP.Outside.L_meta_80966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10067554080 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80966.witness, PEqualNP.Outside.L_meta_80966.mono,
    PEqualNP.Outside.L_meta_80966.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
