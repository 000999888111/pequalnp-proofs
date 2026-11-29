import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74485

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.and, [2, 20]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.or, [15, 22]⟩], 23⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33076583 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74485

theorem PEqualNP.Outside.L_meta_74485 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33076583 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74485.circuit, PEqualNP.Outside.L_meta_74485.gates_ok, PEqualNP.Outside.L_meta_74485.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74485.rep_ok⟩
