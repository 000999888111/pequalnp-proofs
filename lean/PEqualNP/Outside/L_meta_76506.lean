import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76506

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
     ⟨.or, [6, 7]⟩,
     ⟨.or, [8, 11]⟩,
     ⟨.or, [12, 14]⟩,
     ⟨.or, [11, 13]⟩,
     ⟨.or, [10, 13]⟩,
     ⟨.or, [6, 12]⟩,
     ⟨.or, [10, 14]⟩,
     ⟨.or, [7, 19]⟩,
     ⟨.or, [8, 12]⟩,
     ⟨.or, [13, 21]⟩,
     ⟨.and, [0, 16]⟩,
     ⟨.and, [1, 18]⟩,
     ⟨.and, [2, 22]⟩,
     ⟨.and, [3, 17]⟩,
     ⟨.and, [4, 15]⟩,
     ⟨.and, [5, 20]⟩,
     ⟨.or, [23, 24]⟩,
     ⟨.or, [25, 29]⟩,
     ⟨.or, [26, 30]⟩,
     ⟨.or, [27, 31]⟩,
     ⟨.or, [28, 32]⟩], 33⟩

lemma witnessLegal : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  intro i hi w hw
  have bound : i < 22 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 58993800803 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76506

theorem PEqualNP.Outside.L_meta_76506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58993800803 (6 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_76506 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
