import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67594
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 9]⟩,
   ⟨.or, [4, 7]⟩,
   ⟨.or, [5, 12]⟩,
   ⟨.or, [6, 14]⟩,
   ⟨.or, [11, 13]⟩,
   ⟨.or, [16, 8]⟩,
   ⟨.or, [17, 0]⟩,
   ⟨.or, [15, 10]⟩,
   ⟨.or, [19, 8]⟩,
   ⟨.or, [20, 2]⟩,
   ⟨.or, [5, 2]⟩,
   ⟨.or, [22, 1]⟩,
   ⟨.or, [11, 9]⟩,
   ⟨.and, [15, 18]⟩,
   ⟨.and, [16, 21]⟩,
   ⟨.and, [23, 24]⟩,
   ⟨.or, [25, 26]⟩,
   ⟨.or, [28, 27]⟩], 29⟩

theorem monotone : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_67594

theorem PEqualNP.Outside.L_meta_67594 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49888799241 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67594.witness, PEqualNP.Outside.L_meta_67594.monotone, PEqualNP.Outside.L_meta_67594.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
