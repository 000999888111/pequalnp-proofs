import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73627

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [8, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [18, 22]⟩,
    ⟨.or, [14, 23]⟩], 24⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621415 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73627

theorem PEqualNP.Outside.L_meta_73627 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621415 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73627.circuit, PEqualNP.Outside.L_meta_73627.gates_ok, PEqualNP.Outside.L_meta_73627.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73627.rep_ok⟩
