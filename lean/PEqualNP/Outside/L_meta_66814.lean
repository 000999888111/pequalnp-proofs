import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66814

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 18]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 21]⟩,
    ⟨.and, [11, 22]⟩,
    ⟨.or, [20, 23]⟩,
    ⟨.or, [19, 24]⟩,
    ⟨.or, [17, 25]⟩,
    ⟨.or, [14, 26]⟩], 27⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36652103729 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66814

theorem PEqualNP.Outside.L_meta_66814 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36652103729 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66814.circuit, PEqualNP.Outside.L_meta_66814.gates_ok, PEqualNP.Outside.L_meta_66814.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66814.rep_ok⟩
