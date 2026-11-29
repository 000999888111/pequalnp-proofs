import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70504

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.and, [0, 5]⟩,
     ⟨.and, [1, 12]⟩,
     ⟨.and, [2, 13]⟩,
     ⟨.and, [3, 11]⟩,
     ⟨.and, [4, 14]⟩,
     ⟨.or, [15, 16]⟩,
     ⟨.or, [17, 20]⟩,
     ⟨.or, [18, 21]⟩,
     ⟨.or, [19, 22]⟩], 23⟩

lemma witnessLegal : FanInTwo witness := by
  simp [FanInTwo, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 14 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 16133345 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70504

theorem PEqualNP.Outside.L_meta_70504 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_70504 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
