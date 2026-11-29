import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67364

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 22]⟩,
    ⟨.and, [6, 23]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [5, 26]⟩,
    ⟨.or, [1, 27]⟩,
    ⟨.and, [25, 28]⟩,
    ⟨.or, [24, 29]⟩,
    ⟨.or, [21, 30]⟩,
    ⟨.or, [18, 31]⟩,
    ⟨.or, [15, 32]⟩], 33⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18415064824 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67364

theorem PEqualNP.Outside.L_meta_67364 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18415064824 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67364.circuit, PEqualNP.Outside.L_meta_67364.gates_ok, PEqualNP.Outside.L_meta_67364.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67364.rep_ok⟩
