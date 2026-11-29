import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72677

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [0, 17]⟩,
    ⟨.and, [6, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [14, 20]⟩,
    ⟨.or, [12, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559207 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72677

theorem PEqualNP.Outside.L_meta_72677 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559207 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72677.circuit, PEqualNP.Outside.L_meta_72677.gates_ok, PEqualNP.Outside.L_meta_72677.reads_ok, by decide,
    PEqualNP.Outside.L_meta_72677.rep_ok⟩
