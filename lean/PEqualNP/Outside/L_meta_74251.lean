import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74251

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 3]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [6, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [5, 18]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [4, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [17, 22]⟩], 23⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080993 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74251

theorem PEqualNP.Outside.L_meta_74251 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080993 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74251.circuit, PEqualNP.Outside.L_meta_74251.gates_ok, PEqualNP.Outside.L_meta_74251.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74251.rep_ok⟩
