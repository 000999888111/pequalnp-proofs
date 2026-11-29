import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62920

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790112 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_62920

theorem PEqualNP.Outside.L_meta_62920 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790112 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62920.circuit, PEqualNP.Outside.L_meta_62920.gates_ok, PEqualNP.Outside.L_meta_62920.reads_ok, by decide,
    PEqualNP.Outside.L_meta_62920.rep_ok⟩
