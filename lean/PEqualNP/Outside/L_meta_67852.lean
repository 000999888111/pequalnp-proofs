import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67852

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [10, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 19]⟩,
    ⟨.and, [6, 20]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [9, 22]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [0, 24]⟩,
    ⟨.or, [5, 25]⟩,
    ⟨.and, [23, 26]⟩,
    ⟨.or, [21, 27]⟩,
    ⟨.or, [18, 28]⟩,
    ⟨.or, [15, 29]⟩], 30⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15163145737 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67852

theorem PEqualNP.Outside.L_meta_67852 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15163145737 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67852.circuit, PEqualNP.Outside.L_meta_67852.gates_ok, PEqualNP.Outside.L_meta_67852.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67852.rep_ok⟩
