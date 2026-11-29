import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74411

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943335 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74411

theorem PEqualNP.Outside.L_meta_74411 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943335 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74411.circuit, PEqualNP.Outside.L_meta_74411.gates_ok, PEqualNP.Outside.L_meta_74411.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74411.rep_ok⟩
