import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76036

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [23, 18]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩], 26⟩

theorem fits : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_76036

theorem PEqualNP.Outside.L_meta_76036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76036.witness, PEqualNP.Outside.L_meta_76036.fits, by decide +kernel, by decide, by decide +kernel⟩
