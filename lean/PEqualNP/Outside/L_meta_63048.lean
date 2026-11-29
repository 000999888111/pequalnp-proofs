import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63048

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [5, 17]⟩], 18⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771041 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_63048

theorem PEqualNP.Outside.L_meta_63048 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771041 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63048.circuit, PEqualNP.Outside.L_meta_63048.gates_ok, PEqualNP.Outside.L_meta_63048.reads_ok, by decide,
    PEqualNP.Outside.L_meta_63048.rep_ok⟩
