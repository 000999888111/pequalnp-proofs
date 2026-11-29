import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_76126

def gates : List Gate :=
  [⟨.or, [3, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.or, [0, 16]⟩,
    ⟨.or, [2, 14]⟩,
    ⟨.or, [3, 17]⟩,
    ⟨.or, [8, 17]⟩,
    ⟨.or, [6, 20]⟩,
    ⟨.and, [19, 21]⟩,
    ⟨.or, [11, 22]⟩,
    ⟨.or, [12, 18]⟩,
    ⟨.and, [12, 18]⟩,
    ⟨.or, [1, 25]⟩,
    ⟨.or, [7, 24]⟩,
    ⟨.and, [21, 26]⟩,
    ⟨.and, [23, 27]⟩,
    ⟨.or, [28, 29]⟩]

def circ : Circuit := ⟨gates, 30⟩

theorem circ_mono : Monotone2 circ := by
  simp [Monotone2, circ, gates]

theorem circ_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circ := by
  decide +kernel

end PEqualNP.Outside.L_meta_76126

theorem PEqualNP.Outside.L_meta_76126 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12647859531 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76126.circ, PEqualNP.Outside.L_meta_76126.circ_mono, PEqualNP.Outside.L_meta_76126.circ_rb, by decide, ?_⟩
  unfold Represents
  decide +kernel
