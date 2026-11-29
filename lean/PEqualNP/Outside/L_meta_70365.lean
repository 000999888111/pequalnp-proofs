import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70365

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
     ⟨.or, [5, 6]⟩,
     ⟨.or, [5, 7]⟩,
     ⟨.or, [6, 7]⟩,
     ⟨.or, [8, 13]⟩,
     ⟨.or, [5, 14]⟩,
     ⟨.and, [10, 11]⟩,
     ⟨.and, [2, 12]⟩,
     ⟨.and, [3, 13]⟩,
     ⟨.and, [4, 15]⟩,
     ⟨.or, [16, 17]⟩,
     ⟨.or, [18, 20]⟩,
     ⟨.or, [19, 21]⟩], 22⟩

lemma witnessLegal : FanInTwo witness := by
  simp [FanInTwo, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 13 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 15930467 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70365

theorem PEqualNP.Outside.L_meta_70365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15930467 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_70365 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
