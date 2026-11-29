import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67412

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [11, 18]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [19, 23]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [4, 26]⟩,
    ⟨.or, [25, 27]⟩,
    ⟨.or, [24, 28]⟩,
    ⟨.or, [22, 29]⟩,
    ⟨.or, [17, 30]⟩], 31⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24954159047 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67412

theorem PEqualNP.Outside.L_meta_67412 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24954159047 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67412.circuit, PEqualNP.Outside.L_meta_67412.gates_ok, PEqualNP.Outside.L_meta_67412.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67412.rep_ok⟩
