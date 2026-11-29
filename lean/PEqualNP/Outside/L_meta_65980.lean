import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65980

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
     ⟨.or, [4, 10]⟩,
     ⟨.or, [2, 11]⟩,
     ⟨.or, [0, 11]⟩,
     ⟨.and, [5, 12]⟩,
     ⟨.and, [6, 13]⟩,
     ⟨.or, [2, 3]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.and, [16, 17]⟩,
     ⟨.and, [4, 9]⟩,
     ⟨.or, [14, 15]⟩,
     ⟨.or, [18, 19]⟩,
     ⟨.or, [20, 21]⟩], 22⟩

lemma witnessMonotone : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 13 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 20427874 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_65980

theorem PEqualNP.Outside.L_meta_65980 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20427874 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_65980 in
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide, witnessCorrect⟩
