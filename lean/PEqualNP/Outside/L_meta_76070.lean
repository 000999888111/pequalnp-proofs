import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76070

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- Three terms joined by OR. Two terms reuse wire 12, the OR of the last row and column. -/
def circuit : Circuit :=
  ⟨[⟨.or, [5, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 12]⟩,
    ⟨.or, [6, 8]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 18]⟩, ⟨.or, [9, 19]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [22, 20]⟩,
    ⟨.and, [13, 16]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [26, 25]⟩], 27⟩

theorem monotone : Monotone2 circuit := by
  simp [Monotone2, circuit]

theorem readsBack : NestedCover.ReadsBack 12 circuit := by decide +kernel

theorem represents : Represents (fun (i : Fin 6) (j : Fin 6) =>
    Nat.testBit 28468708193 (6 * i.val + j.val)) circuit := by decide +kernel

end PEqualNP.Outside.L_meta_76070

theorem PEqualNP.Outside.L_meta_76070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28468708193 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_76070.circuit, PEqualNP.Outside.L_meta_76070.monotone,
    PEqualNP.Outside.L_meta_76070.readsBack, by decide, PEqualNP.Outside.L_meta_76070.represents⟩
