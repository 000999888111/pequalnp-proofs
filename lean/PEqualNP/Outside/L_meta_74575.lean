import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74575

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 9]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [0, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148463 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74575

theorem PEqualNP.Outside.L_meta_74575 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148463 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74575.circuit, PEqualNP.Outside.L_meta_74575.gates_ok, PEqualNP.Outside.L_meta_74575.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74575.rep_ok⟩
