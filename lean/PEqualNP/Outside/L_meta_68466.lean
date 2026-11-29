import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68466

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [11, 17]⟩,
    ⟨.or, [8, 18]⟩,
    ⟨.or, [6, 19]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [21, 22]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [0, 24]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 22]⟩,
    ⟨.or, [11, 27]⟩,
    ⟨.or, [3, 28]⟩,
    ⟨.or, [1, 29]⟩,
    ⟨.and, [26, 30]⟩,
    ⟨.or, [25, 31]⟩,
    ⟨.or, [23, 32]⟩,
    ⟨.and, [20, 33]⟩,
    ⟨.or, [16, 34]⟩], 35⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33258477268 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_68466

theorem PEqualNP.Outside.L_meta_68466 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33258477268 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_68466.circuit, PEqualNP.Outside.L_meta_68466.gates_ok, PEqualNP.Outside.L_meta_68466.reads_ok, by decide,
    PEqualNP.Outside.L_meta_68466.rep_ok⟩
