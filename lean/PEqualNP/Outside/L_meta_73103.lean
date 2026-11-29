import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73103

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 7]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [17, 22]⟩,
    ⟨.or, [14, 23]⟩], 24⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658535 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73103

theorem PEqualNP.Outside.L_meta_73103 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658535 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73103.circuit, PEqualNP.Outside.L_meta_73103.gates_ok, PEqualNP.Outside.L_meta_73103.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73103.rep_ok⟩
