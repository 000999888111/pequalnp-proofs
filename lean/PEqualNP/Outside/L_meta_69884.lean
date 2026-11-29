import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69884

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
     ⟨.or, [2, 3]⟩,
     ⟨.or, [0, 10]⟩,
     ⟨.or, [0, 11]⟩,
     ⟨.or, [1, 11]⟩,
     ⟨.and, [5, 12]⟩,
     ⟨.and, [6, 13]⟩,
     ⟨.and, [7, 14]⟩,
     ⟨.and, [4, 8]⟩,
     ⟨.or, [15, 16]⟩,
     ⟨.or, [17, 19]⟩,
     ⟨.or, [18, 20]⟩], 21⟩

lemma witnessLegal : FanInTwo witness := by
  simp [FanInTwo, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 12 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 8624291 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_69884

theorem PEqualNP.Outside.L_meta_69884 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8624291 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_69884 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
