import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74269

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [12, 18]⟩,
    ⟨.or, [10, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081059 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74269

theorem PEqualNP.Outside.L_meta_74269 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081059 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74269.circuit, PEqualNP.Outside.L_meta_74269.gates_ok, PEqualNP.Outside.L_meta_74269.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74269.rep_ok⟩
