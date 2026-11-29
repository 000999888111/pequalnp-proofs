import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73031

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [3, 17]⟩,
    ⟨.and, [6, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [15, 20]⟩,
    ⟨.or, [13, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658275 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73031

theorem PEqualNP.Outside.L_meta_73031 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658275 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73031.circuit, PEqualNP.Outside.L_meta_73031.gates_ok, PEqualNP.Outside.L_meta_73031.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73031.rep_ok⟩
