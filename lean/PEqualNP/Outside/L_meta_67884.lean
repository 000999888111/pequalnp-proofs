import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67884

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 11]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [10, 20]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 22]⟩,
    ⟨.and, [9, 23]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [22, 25]⟩,
    ⟨.or, [24, 26]⟩,
    ⟨.or, [21, 27]⟩,
    ⟨.or, [19, 28]⟩,
    ⟨.or, [15, 29]⟩], 30⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51391435160 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67884

theorem PEqualNP.Outside.L_meta_67884 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51391435160 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67884.circuit, PEqualNP.Outside.L_meta_67884.gates_ok, PEqualNP.Outside.L_meta_67884.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67884.rep_ok⟩
