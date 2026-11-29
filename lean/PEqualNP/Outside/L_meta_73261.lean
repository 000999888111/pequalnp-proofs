import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73261

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [0, 16]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [9, 18]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [15, 20]⟩,
    ⟨.or, [12, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662703 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73261

theorem PEqualNP.Outside.L_meta_73261 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662703 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73261.circuit, PEqualNP.Outside.L_meta_73261.gates_ok, PEqualNP.Outside.L_meta_73261.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73261.rep_ok⟩
