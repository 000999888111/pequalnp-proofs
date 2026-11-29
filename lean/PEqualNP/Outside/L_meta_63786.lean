import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63786

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [5, 17]⟩], 18⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235617 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_63786

theorem PEqualNP.Outside.L_meta_63786 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235617 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63786.circuit, PEqualNP.Outside.L_meta_63786.gates_ok, PEqualNP.Outside.L_meta_63786.reads_ok, by decide,
    PEqualNP.Outside.L_meta_63786.rep_ok⟩
