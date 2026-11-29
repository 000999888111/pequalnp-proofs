import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67680_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def wit : Circuit := ⟨[
  ⟨.or, [6, 8]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.and, [12, 13]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.or, [15, 5]⟩,
  ⟨.and, [7, 16]⟩,
  ⟨.and, [9, 3]⟩,
  ⟨.and, [10, 1]⟩,
  ⟨.or, [15, 3]⟩,
  ⟨.and, [11, 20]⟩,
  ⟨.or, [14, 17]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.or, [22, 23]⟩,
  ⟨.or, [24, 21]⟩], 25⟩

lemma mono : Monotone2 wit := by
  simp [Monotone2, wit]

lemma back : ReadsBack 12 wit := by
  decide +kernel

lemma size : wit.size ≤ 14 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma correct : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2728398277 (6 * i.val + j.val)) wit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67680_aux

theorem PEqualNP.Outside.L_meta_67680 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2728398277 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67680_aux.wit,
    PEqualNP.Outside.L_meta_67680_aux.mono,
    PEqualNP.Outside.L_meta_67680_aux.back,
    PEqualNP.Outside.L_meta_67680_aux.size,
    PEqualNP.Outside.L_meta_67680_aux.correct⟩
