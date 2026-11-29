import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74557

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [4, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144295 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74557

theorem PEqualNP.Outside.L_meta_74557 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144295 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74557.circuit, PEqualNP.Outside.L_meta_74557.gates_ok, PEqualNP.Outside.L_meta_74557.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74557.rep_ok⟩
