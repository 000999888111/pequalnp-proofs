import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66856

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [7, 9]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 19]⟩,
    ⟨.and, [10, 20]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.or, [0, 24]⟩,
    ⟨.and, [23, 25]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [26, 27]⟩,
    ⟨.and, [22, 28]⟩,
    ⟨.or, [21, 29]⟩,
    ⟨.or, [18, 30]⟩,
    ⟨.or, [15, 31]⟩], 32⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41063150609 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66856

theorem PEqualNP.Outside.L_meta_66856 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41063150609 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66856.circuit, PEqualNP.Outside.L_meta_66856.gates_ok, PEqualNP.Outside.L_meta_66856.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66856.rep_ok⟩
