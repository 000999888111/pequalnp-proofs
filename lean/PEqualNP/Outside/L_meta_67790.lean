import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67790

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [19, 7]⟩,
    ⟨.and, [1, 20]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.and, [4, 17]⟩,
    ⟨.and, [5, 18]⟩,
    ⟨.or, [0, 21]⟩,
    ⟨.or, [26, 22]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩], 30⟩

lemma monotone : PEqualNP.MetaComplexity.Monotone2 circuit := by
  simp [PEqualNP.MetaComplexity.Monotone2, circuit]

lemma backwards : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide

set_option maxRecDepth 8192 in
lemma represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30493982655 (6 * i.val + j.val)) circuit := by
  decide

end PEqualNP.Outside.L_meta_67790

theorem PEqualNP.Outside.L_meta_67790 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30493982655 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67790.circuit, PEqualNP.Outside.L_meta_67790.monotone,
    PEqualNP.Outside.L_meta_67790.backwards, by decide, PEqualNP.Outside.L_meta_67790.represents⟩
