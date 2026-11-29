import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65970

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 7]⟩,
     ⟨.and, [0, 10]⟩,
     ⟨.or, [1, 2]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.and, [12, 13]⟩,
     ⟨.or, [5, 6]⟩,
     ⟨.or, [7, 15]⟩,
     ⟨.or, [8, 16]⟩,
     ⟨.and, [3, 17]⟩,
     ⟨.or, [9, 15]⟩,
     ⟨.and, [4, 19]⟩,
     ⟨.or, [11, 14]⟩,
     ⟨.or, [18, 21]⟩,
     ⟨.or, [20, 22]⟩], 23⟩

lemma witnessMonotone : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 14 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 20427141 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_65970

theorem PEqualNP.Outside.L_meta_65970 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427141 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_65970 in
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide, witnessCorrect⟩
