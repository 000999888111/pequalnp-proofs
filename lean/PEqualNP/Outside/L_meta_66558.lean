import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66558

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [9, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.or, [0, 17]⟩,
    ⟨.and, [12, 18]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [13, 23]⟩,
    ⟨.or, [22, 24]⟩,
    ⟨.or, [19, 25]⟩], 26⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1242729864 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66558

theorem PEqualNP.Outside.L_meta_66558 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1242729864 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66558.circuit, PEqualNP.Outside.L_meta_66558.gates_ok, PEqualNP.Outside.L_meta_66558.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66558.rep_ok⟩
