import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67434

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [1, 17]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [4, 20]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [3, 22]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [24, 25]⟩,
    ⟨.or, [23, 26]⟩,
    ⟨.or, [21, 27]⟩,
    ⟨.or, [19, 28]⟩,
    ⟨.or, [14, 29]⟩], 30⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37515732610 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67434

theorem PEqualNP.Outside.L_meta_67434 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37515732610 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67434.circuit, PEqualNP.Outside.L_meta_67434.gates_ok, PEqualNP.Outside.L_meta_67434.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67434.rep_ok⟩
