import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70507

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
     ⟨.or, [5, 7]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.or, [6, 11]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.or, [10, 12]⟩,
     ⟨.and, [0, 11]⟩,
     ⟨.and, [1, 13]⟩,
     ⟨.and, [2, 14]⟩,
     ⟨.and, [3, 12]⟩,
     ⟨.and, [4, 15]⟩,
     ⟨.or, [16, 17]⟩,
     ⟨.or, [18, 21]⟩,
     ⟨.or, [19, 22]⟩,
     ⟨.or, [20, 23]⟩], 24⟩

lemma witnessLegal : FanInTwo witness := by
  simp [FanInTwo, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 15 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 16133349 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70507

theorem PEqualNP.Outside.L_meta_70507 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_70507 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
