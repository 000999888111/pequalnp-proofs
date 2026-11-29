import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68554_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

def wit : Circuit := ⟨[
  ⟨.or, [6, 9]⟩,
  ⟨.or, [12, 10]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.or, [16, 14]⟩,
  ⟨.or, [16, 8]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [16, 19]⟩,
  ⟨.and, [0, 15]⟩,
  ⟨.and, [1, 13]⟩,
  ⟨.and, [3, 17]⟩,
  ⟨.and, [4, 18]⟩,
  ⟨.and, [5, 20]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.or, [23, 24]⟩,
  ⟨.or, [26, 27]⟩,
  ⟨.or, [28, 25]⟩], 29⟩

lemma mono : Monotone2 wit := by
  simp [Monotone2, wit]

lemma back : ReadsBack 12 wit := by
  decide +kernel

lemma size : wit.size ≤ 22 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma correct : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46921156191 (6 * i.val + j.val)) wit := by
  decide +kernel

end PEqualNP.Outside.L_meta_68554_aux

theorem PEqualNP.Outside.L_meta_68554 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46921156191 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68554_aux.wit,
    PEqualNP.Outside.L_meta_68554_aux.mono,
    PEqualNP.Outside.L_meta_68554_aux.back,
    PEqualNP.Outside.L_meta_68554_aux.size,
    PEqualNP.Outside.L_meta_68554_aux.correct⟩
