import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73011

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [9, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.and, [11, 17]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [5, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658145 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73011

theorem PEqualNP.Outside.L_meta_73011 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658145 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73011.circuit, PEqualNP.Outside.L_meta_73011.gates_ok, PEqualNP.Outside.L_meta_73011.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73011.rep_ok⟩
