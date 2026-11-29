import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62060_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := ⟨[
  ⟨.or, [6, 9]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.or, [12, 7]⟩,
  ⟨.or, [14, 8]⟩,
  ⟨.or, [8, 13]⟩,
  ⟨.or, [6, 13]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [18, 8]⟩,
  ⟨.or, [19, 10]⟩,
  ⟨.and, [0, 15]⟩,
  ⟨.and, [1, 11]⟩,
  ⟨.and, [2, 12]⟩,
  ⟨.and, [3, 16]⟩,
  ⟨.and, [4, 17]⟩,
  ⟨.and, [5, 20]⟩,
  ⟨.or, [21, 22]⟩,
  ⟨.or, [27, 23]⟩,
  ⟨.or, [28, 24]⟩,
  ⟨.or, [29, 25]⟩,
  ⟨.or, [30, 26]⟩
], 31⟩

lemma mono : Monotone2 witness := by
  simp [Monotone2, witness]

lemma reads : NestedCover.ReadsBack 12 witness := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma represents : Represents (fun i j : Fin 6 => Nat.testBit 25531815951 (6*i.val+j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62060_aux

theorem PEqualNP.Outside.L_meta_62060 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25531815951 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62060_aux.witness, PEqualNP.Outside.L_meta_62060_aux.mono,
    PEqualNP.Outside.L_meta_62060_aux.reads, by decide, PEqualNP.Outside.L_meta_62060_aux.represents⟩
