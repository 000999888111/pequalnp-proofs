import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67052

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [10, 11]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [8, 17]⟩,
    ⟨.and, [4, 18]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [11, 20]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 23]⟩,
    ⟨.and, [22, 24]⟩,
    ⟨.or, [21, 25]⟩,
    ⟨.or, [19, 26]⟩,
    ⟨.or, [16, 27]⟩,
    ⟨.or, [14, 28]⟩], 29⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35280460104 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67052

theorem PEqualNP.Outside.L_meta_67052 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35280460104 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67052.circuit, PEqualNP.Outside.L_meta_67052.gates_ok, PEqualNP.Outside.L_meta_67052.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67052.rep_ok⟩
