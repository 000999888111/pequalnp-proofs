import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74155

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 18]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983913 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74155

theorem PEqualNP.Outside.L_meta_74155 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983913 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74155.circuit, PEqualNP.Outside.L_meta_74155.gates_ok, PEqualNP.Outside.L_meta_74155.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74155.rep_ok⟩
