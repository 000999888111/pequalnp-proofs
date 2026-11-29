import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74969

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
     ⟨.or, [8, 9]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.or, [7, 11]⟩,
     ⟨.or, [8, 12]⟩,
     ⟨.or, [9, 12]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.or, [5, 13]⟩,
     ⟨.or, [6, 13]⟩,
     ⟨.and, [0, 14]⟩,
     ⟨.and, [1, 15]⟩,
     ⟨.and, [2, 16]⟩,
     ⟨.and, [3, 17]⟩,
     ⟨.and, [4, 18]⟩,
     ⟨.or, [19, 20]⟩,
     ⟨.or, [21, 24]⟩,
     ⟨.or, [22, 25]⟩,
     ⟨.or, [23, 26]⟩], 27⟩

lemma witnessLegal : FanInTwo witness := by
  simp [FanInTwo, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 18 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 32435951 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_74969

theorem PEqualNP.Outside.L_meta_74969 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32435951 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_74969 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
