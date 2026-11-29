import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74479

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.and, [15, 20]⟩,
    ⟨.or, [13, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074403 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74479

theorem PEqualNP.Outside.L_meta_74479 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074403 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74479.circuit, PEqualNP.Outside.L_meta_74479.gates_ok, PEqualNP.Outside.L_meta_74479.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74479.rep_ok⟩
