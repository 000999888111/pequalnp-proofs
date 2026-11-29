import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67844

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 17]⟩,
    ⟨.and, [6, 18]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.or, [5, 21]⟩,
    ⟨.or, [7, 22]⟩,
    ⟨.and, [20, 23]⟩,
    ⟨.or, [19, 24]⟩,
    ⟨.or, [8, 25]⟩,
    ⟨.or, [16, 26]⟩], 27⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38744487934 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67844

theorem PEqualNP.Outside.L_meta_67844 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38744487934 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67844.circuit, PEqualNP.Outside.L_meta_67844.gates_ok, PEqualNP.Outside.L_meta_67844.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67844.rep_ok⟩
