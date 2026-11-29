import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66594

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩,
    ⟨.or, [6, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 8]⟩, ⟨.and, [13, 17]⟩, ⟨.and, [4, 16]⟩,
    ⟨.or, [18, 19]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_66594

theorem PEqualNP.Outside.L_meta_66594 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66594.circuit, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_66594.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
