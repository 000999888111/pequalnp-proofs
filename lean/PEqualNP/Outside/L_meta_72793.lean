import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72793

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.or, [1, 16]⟩,
    ⟨.or, [8, 17]⟩,
    ⟨.and, [14, 18]⟩,
    ⟨.or, [13, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563503 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72793

theorem PEqualNP.Outside.L_meta_72793 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563503 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72793.circuit, PEqualNP.Outside.L_meta_72793.gates_ok, PEqualNP.Outside.L_meta_72793.reads_ok, by decide,
    PEqualNP.Outside.L_meta_72793.rep_ok⟩
