import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73263

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 4]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [7, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 18]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [17, 23]⟩], 24⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662735 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73263

theorem PEqualNP.Outside.L_meta_73263 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662735 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73263.circuit, PEqualNP.Outside.L_meta_73263.gates_ok, PEqualNP.Outside.L_meta_73263.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73263.rep_ok⟩
