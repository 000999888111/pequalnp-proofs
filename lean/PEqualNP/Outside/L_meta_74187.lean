import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74187

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [10, 17]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.or, [5, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057633 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74187

theorem PEqualNP.Outside.L_meta_74187 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057633 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74187.circuit, PEqualNP.Outside.L_meta_74187.gates_ok, PEqualNP.Outside.L_meta_74187.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74187.rep_ok⟩
