import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74287

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [11, 18]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [10, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74287

theorem PEqualNP.Outside.L_meta_74287 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74287.circuit, PEqualNP.Outside.L_meta_74287.gates_ok, PEqualNP.Outside.L_meta_74287.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74287.rep_ok⟩
