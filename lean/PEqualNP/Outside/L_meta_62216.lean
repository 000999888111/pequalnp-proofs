import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62216

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7475297 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_62216

theorem PEqualNP.Outside.L_meta_62216 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7475297 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62216.circuit, PEqualNP.Outside.L_meta_62216.gates_ok, PEqualNP.Outside.L_meta_62216.reads_ok, by decide,
    PEqualNP.Outside.L_meta_62216.rep_ok⟩
