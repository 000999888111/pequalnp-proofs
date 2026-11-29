import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62280

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [10, 16]⟩,
    ⟨.and, [12, 17]⟩,
    ⟨.or, [14, 18]⟩], 19⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573601 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_62280

theorem PEqualNP.Outside.L_meta_62280 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7573601 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62280.circuit, PEqualNP.Outside.L_meta_62280.gates_ok, PEqualNP.Outside.L_meta_62280.reads_ok, by decide,
    PEqualNP.Outside.L_meta_62280.rep_ok⟩
