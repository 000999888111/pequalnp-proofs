import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80088

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [2, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [19, 24]⟩], 25⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43228886313 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_80088

theorem PEqualNP.Outside.L_meta_80088 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43228886313 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_80088.circuit, PEqualNP.Outside.L_meta_80088.gates_ok, PEqualNP.Outside.L_meta_80088.reads_ok, by decide,
    PEqualNP.Outside.L_meta_80088.rep_ok⟩
