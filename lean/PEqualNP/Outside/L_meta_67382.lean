import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67382

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [5, 25]⟩,
    ⟨.and, [24, 26]⟩,
    ⟨.or, [23, 27]⟩,
    ⟨.or, [22, 28]⟩,
    ⟨.or, [19, 29]⟩,
    ⟨.or, [15, 30]⟩], 31⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67382

theorem PEqualNP.Outside.L_meta_67382 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67382.circuit, PEqualNP.Outside.L_meta_67382.gates_ok, PEqualNP.Outside.L_meta_67382.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67382.rep_ok⟩
