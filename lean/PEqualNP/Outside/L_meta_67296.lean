import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67296

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 19]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [11, 21]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.or, [2, 23]⟩,
    ⟨.and, [18, 24]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [11, 26]⟩,
    ⟨.and, [4, 27]⟩,
    ⟨.or, [25, 28]⟩,
    ⟨.or, [17, 29]⟩], 30⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56529647556 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67296

theorem PEqualNP.Outside.L_meta_67296 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56529647556 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67296.circuit, PEqualNP.Outside.L_meta_67296.gates_ok, PEqualNP.Outside.L_meta_67296.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67296.rep_ok⟩
