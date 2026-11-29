import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [13, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74193

theorem PEqualNP.Outside.L_meta_74193 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74193.circuit, PEqualNP.Outside.L_meta_74193.gates_ok, PEqualNP.Outside.L_meta_74193.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74193.rep_ok⟩
