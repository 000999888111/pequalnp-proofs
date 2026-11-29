import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67446

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [8, 20]⟩,
    ⟨.and, [5, 21]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [11, 23]⟩,
    ⟨.or, [10, 24]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [25, 26]⟩,
    ⟨.or, [22, 27]⟩,
    ⟨.or, [19, 28]⟩,
    ⟨.or, [14, 29]⟩], 30⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22598890220 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67446

theorem PEqualNP.Outside.L_meta_67446 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22598890220 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67446.circuit, PEqualNP.Outside.L_meta_67446.gates_ok, PEqualNP.Outside.L_meta_67446.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67446.rep_ok⟩
