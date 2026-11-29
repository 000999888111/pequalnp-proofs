import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74571

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [1, 17]⟩,
    ⟨.and, [16, 18]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [14, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74571

theorem PEqualNP.Outside.L_meta_74571 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74571.circuit, PEqualNP.Outside.L_meta_74571.gates_ok, PEqualNP.Outside.L_meta_74571.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74571.rep_ok⟩
