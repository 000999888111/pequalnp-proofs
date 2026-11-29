import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66970

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [0, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [7, 21]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [12, 23]⟩,
    ⟨.or, [0, 24]⟩,
    ⟨.or, [1, 25]⟩,
    ⟨.and, [22, 26]⟩,
    ⟨.and, [21, 27]⟩,
    ⟨.or, [20, 28]⟩,
    ⟨.or, [19, 29]⟩,
    ⟨.or, [15, 30]⟩], 31⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50668991516 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66970

theorem PEqualNP.Outside.L_meta_66970 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50668991516 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66970.circuit, PEqualNP.Outside.L_meta_66970.gates_ok, PEqualNP.Outside.L_meta_66970.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66970.rep_ok⟩
