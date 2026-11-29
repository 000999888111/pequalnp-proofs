import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66960

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [2, 20]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [19, 23]⟩,
    ⟨.or, [16, 24]⟩,
    ⟨.or, [14, 25]⟩], 26⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66960

theorem PEqualNP.Outside.L_meta_66960 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66960.circuit, PEqualNP.Outside.L_meta_66960.gates_ok, PEqualNP.Outside.L_meta_66960.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66960.rep_ok⟩
