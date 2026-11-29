import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68168_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [6, 7]⟩,
  ⟨.or, [12, 11]⟩,
  ⟨.and, [0, 13]⟩,
  ⟨.or, [12, 9]⟩,
  ⟨.or, [15, 10]⟩,
  ⟨.and, [1, 16]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [18, 10]⟩,
  ⟨.and, [2, 19]⟩,
  ⟨.or, [7, 10]⟩,
  ⟨.and, [3, 21]⟩,
  ⟨.or, [6, 8]⟩,
  ⟨.or, [23, 9]⟩,
  ⟨.or, [24, 11]⟩,
  ⟨.and, [4, 25]⟩,
  ⟨.or, [12, 8]⟩,
  ⟨.or, [27, 10]⟩,
  ⟨.or, [28, 11]⟩,
  ⟨.and, [5, 29]⟩,
  ⟨.or, [14, 17]⟩,
  ⟨.or, [31, 20]⟩,
  ⟨.or, [32, 22]⟩,
  ⟨.or, [33, 26]⟩,
  ⟨.or, [34, 30]⟩
], 35⟩

lemma mono : Monotone2 witness := by
  simp [Monotone2, witness]

lemma reads : NestedCover.ReadsBack 12 witness := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma represents : Represents (fun i j : Fin 6 => Nat.testBit 59815610083 (6*i.val+j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_68168_aux

theorem PEqualNP.Outside.L_meta_68168 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59815610083 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68168_aux.witness, PEqualNP.Outside.L_meta_68168_aux.mono,
    PEqualNP.Outside.L_meta_68168_aux.reads, by decide, PEqualNP.Outside.L_meta_68168_aux.represents⟩
