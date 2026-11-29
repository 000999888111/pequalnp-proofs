import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66928

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [11, 20]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [9, 23]⟩,
    ⟨.or, [0, 22]⟩,
    ⟨.and, [24, 25]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.and, [21, 28]⟩,
    ⟨.or, [19, 29]⟩,
    ⟨.or, [16, 30]⟩], 31⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44764099174 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66928

theorem PEqualNP.Outside.L_meta_66928 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44764099174 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66928.circuit, PEqualNP.Outside.L_meta_66928.gates_ok, PEqualNP.Outside.L_meta_66928.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66928.rep_ok⟩
