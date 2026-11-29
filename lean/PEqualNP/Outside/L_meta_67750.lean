import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67750

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [7, 20]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [10, 22]⟩,
    ⟨.and, [21, 23]⟩,
    ⟨.or, [19, 24]⟩,
    ⟨.or, [16, 25]⟩], 26⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8007042879 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67750

theorem PEqualNP.Outside.L_meta_67750 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8007042879 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67750.circuit, PEqualNP.Outside.L_meta_67750.gates_ok, PEqualNP.Outside.L_meta_67750.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67750.rep_ok⟩
