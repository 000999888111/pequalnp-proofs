import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66572

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [2, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.and, [20, 23]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [25, 26]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [19, 28]⟩,
    ⟨.or, [15, 29]⟩], 30⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6283484455 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66572

theorem PEqualNP.Outside.L_meta_66572 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6283484455 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66572.circuit, PEqualNP.Outside.L_meta_66572.gates_ok, PEqualNP.Outside.L_meta_66572.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66572.rep_ok⟩
