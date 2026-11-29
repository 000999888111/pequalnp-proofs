import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69916

open PEqualNP.CircuitLowerBounds

/-- The last three rows share column 3. The first two rows share column 0,
and row 1 also accepts columns 1 and 2. -/
def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [10]⟩,
    ⟨.and, [15, 8]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_69916

open PEqualNP.Outside.L_meta_69916

theorem PEqualNP.Outside.L_meta_69916 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8659169 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · have h : ∀ j : Fin 8, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs,
        i < 10 + j.val := by decide
    intro j hj
    exact h ⟨j, hj⟩
