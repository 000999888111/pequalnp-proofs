import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66780

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [6, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 23]⟩,
    ⟨.and, [9, 24]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [28, 29]⟩,
    ⟨.or, [27, 30]⟩,
    ⟨.or, [26, 31]⟩,
    ⟨.or, [25, 32]⟩,
    ⟨.or, [22, 33]⟩,
    ⟨.or, [18, 34]⟩,
    ⟨.or, [14, 35]⟩], 36⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23785884839 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66780

theorem PEqualNP.Outside.L_meta_66780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23785884839 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66780.circuit, PEqualNP.Outside.L_meta_66780.gates_ok, PEqualNP.Outside.L_meta_66780.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66780.rep_ok⟩
