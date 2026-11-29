import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74121

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 17]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 19]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [16, 21]⟩,
    ⟨.or, [12, 22]⟩], 23⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983779 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74121

theorem PEqualNP.Outside.L_meta_74121 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983779 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74121.circuit, PEqualNP.Outside.L_meta_74121.gates_ok, PEqualNP.Outside.L_meta_74121.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74121.rep_ok⟩
