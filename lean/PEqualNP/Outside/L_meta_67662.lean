import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67662

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 9]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [6, 16]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [1, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [1, 22]⟩,
    ⟨.or, [2, 23]⟩,
    ⟨.or, [9, 24]⟩,
    ⟨.and, [21, 25]⟩,
    ⟨.or, [20, 26]⟩,
    ⟨.or, [15, 27]⟩], 28⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7720470487 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67662

theorem PEqualNP.Outside.L_meta_67662 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7720470487 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67662.circuit, PEqualNP.Outside.L_meta_67662.gates_ok, PEqualNP.Outside.L_meta_67662.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67662.rep_ok⟩
