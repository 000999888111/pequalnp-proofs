import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68340_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def wit : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [13, 11]⟩,
  ⟨.or, [6, 10]⟩,
  ⟨.or, [15, 9]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [13, 17]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.or, [19, 7]⟩,
  ⟨.and, [12, 14]⟩,
  ⟨.and, [2, 16]⟩,
  ⟨.and, [3, 18]⟩,
  ⟨.and, [4, 15]⟩,
  ⟨.and, [5, 20]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.or, [23, 24]⟩,
  ⟨.or, [26, 27]⟩,
  ⟨.or, [28, 25]⟩], 29⟩

lemma mono : Monotone2 wit := by
  simp [Monotone2, wit]

lemma back : ReadsBack 12 wit := by
  decide +kernel

lemma size : wit.size ≤ 19 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma correct : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28206537516 (6 * i.val + j.val)) wit := by
  decide +kernel

end PEqualNP.Outside.L_meta_68340_aux

theorem PEqualNP.Outside.L_meta_68340 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28206537516 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68340_aux.wit,
    PEqualNP.Outside.L_meta_68340_aux.mono,
    PEqualNP.Outside.L_meta_68340_aux.back,
    PEqualNP.Outside.L_meta_68340_aux.size,
    PEqualNP.Outside.L_meta_68340_aux.correct⟩
