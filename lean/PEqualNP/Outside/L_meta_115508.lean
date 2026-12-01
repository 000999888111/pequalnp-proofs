import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_115508

private def witness115508 : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_115508

theorem PEqualNP.Outside.L_meta_115508 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧
      ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) =
        (16909585770718341288 * 2 ^ 64 + 16909515401940478120 : ℕ).testBit
          (PEqualNP.MetaComplexity.tableIndex x) := by
  let witness := PEqualNP.Outside.L_meta_115508.witness115508
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp [witness, PEqualNP.Outside.L_meta_115508.witness115508] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
