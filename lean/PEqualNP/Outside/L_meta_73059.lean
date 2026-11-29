import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73059

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [7, 17]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.or, [14, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658403 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73059

theorem PEqualNP.Outside.L_meta_73059 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658403 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73059.circuit, PEqualNP.Outside.L_meta_73059.gates_ok, PEqualNP.Outside.L_meta_73059.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73059.rep_ok⟩
