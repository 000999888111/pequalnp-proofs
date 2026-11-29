import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74245

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 17]⟩,
    ⟨.and, [8, 18]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [16, 21]⟩,
    ⟨.or, [13, 22]⟩], 23⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080869 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74245

theorem PEqualNP.Outside.L_meta_74245 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080869 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74245.circuit, PEqualNP.Outside.L_meta_74245.gates_ok, PEqualNP.Outside.L_meta_74245.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74245.rep_ok⟩
