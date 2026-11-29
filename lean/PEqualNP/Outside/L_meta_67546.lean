import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67546

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [0, 15]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [1, 18]⟩,
    ⟨.and, [11, 19]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 21]⟩,
    ⟨.or, [9, 17]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [23, 24]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [20, 26]⟩,
    ⟨.or, [16, 27]⟩,
    ⟨.or, [14, 28]⟩], 29⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35518573086 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67546

theorem PEqualNP.Outside.L_meta_67546 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35518573086 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67546.circuit, PEqualNP.Outside.L_meta_67546.gates_ok, PEqualNP.Outside.L_meta_67546.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67546.rep_ok⟩
