import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73061

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 3]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [4, 17]⟩,
    ⟨.or, [6, 18]⟩,
    ⟨.and, [16, 19]⟩,
    ⟨.or, [15, 20]⟩,
    ⟨.or, [5, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658405 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73061

theorem PEqualNP.Outside.L_meta_73061 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658405 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73061.circuit, PEqualNP.Outside.L_meta_73061.gates_ok, PEqualNP.Outside.L_meta_73061.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73061.rep_ok⟩
