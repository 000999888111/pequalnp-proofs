import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74963

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [6, 7]⟩,
     ⟨.or, [5, 9]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.or, [8, 11]⟩,
     ⟨.or, [5, 12]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.or, [6, 13]⟩,
     ⟨.or, [7, 13]⟩,
     ⟨.and, [0, 12]⟩,
     ⟨.and, [1, 14]⟩,
     ⟨.and, [2, 15]⟩,
     ⟨.and, [3, 16]⟩,
     ⟨.and, [4, 17]⟩,
     ⟨.or, [18, 19]⟩,
     ⟨.or, [20, 23]⟩,
     ⟨.or, [21, 24]⟩,
     ⟨.or, [22, 25]⟩], 26⟩

lemma witnessLegal : FanInTwo witness := by
  simp [FanInTwo, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 17 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 31317486 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_74963

theorem PEqualNP.Outside.L_meta_74963 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317486 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_74963 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
