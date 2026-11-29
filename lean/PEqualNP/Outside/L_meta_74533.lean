import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74533

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [5, 16]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [3, 18]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143973 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74533

theorem PEqualNP.Outside.L_meta_74533 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143973 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74533.circuit, PEqualNP.Outside.L_meta_74533.gates_ok, PEqualNP.Outside.L_meta_74533.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74533.rep_ok⟩
