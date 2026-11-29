import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67930_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def wit : Circuit := ⟨[
  ⟨.or, [6, 9]⟩,
  ⟨.or, [7, 11]⟩,
  ⟨.or, [12, 13]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [12, 15]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.or, [13, 18]⟩,
  ⟨.and, [0, 14]⟩,
  ⟨.and, [1, 8]⟩,
  ⟨.and, [2, 16]⟩,
  ⟨.and, [3, 6]⟩,
  ⟨.and, [4, 17]⟩,
  ⟨.and, [5, 19]⟩,
  ⟨.or, [20, 21]⟩,
  ⟨.or, [22, 23]⟩,
  ⟨.or, [24, 25]⟩,
  ⟨.or, [26, 27]⟩,
  ⟨.or, [29, 28]⟩], 30⟩

lemma mono : Monotone2 wit := by
  simp [Monotone2, wit]

lemma back : ReadsBack 12 wit := by
  decide +kernel

lemma size : wit.size ≤ 20 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma correct : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58385035563 (6 * i.val + j.val)) wit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67930_aux

theorem PEqualNP.Outside.L_meta_67930 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58385035563 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67930_aux.wit,
    PEqualNP.Outside.L_meta_67930_aux.mono,
    PEqualNP.Outside.L_meta_67930_aux.back,
    PEqualNP.Outside.L_meta_67930_aux.size,
    PEqualNP.Outside.L_meta_67930_aux.correct⟩
