import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74031

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [12, 17]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [18, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25977583 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74031

theorem PEqualNP.Outside.L_meta_74031 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25977583 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74031.circuit, PEqualNP.Outside.L_meta_74031.gates_ok, PEqualNP.Outside.L_meta_74031.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74031.rep_ok⟩
