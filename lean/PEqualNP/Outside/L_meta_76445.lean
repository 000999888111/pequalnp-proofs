import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76445

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [7, 11]⟩,
     ⟨.or, [10, 12]⟩,
     ⟨.or, [9, 12]⟩,
     ⟨.or, [8, 12]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.or, [8, 16]⟩,
     ⟨.or, [9, 10]⟩,
     ⟨.or, [6, 18]⟩,
     ⟨.and, [0, 17]⟩,
     ⟨.and, [1, 7]⟩,
     ⟨.and, [2, 13]⟩,
     ⟨.and, [3, 19]⟩,
     ⟨.and, [4, 14]⟩,
     ⟨.and, [5, 15]⟩,
     ⟨.or, [20, 21]⟩,
     ⟨.or, [22, 26]⟩,
     ⟨.or, [23, 27]⟩,
     ⟨.or, [24, 28]⟩,
     ⟨.or, [25, 29]⟩], 30⟩

lemma witnessLegal : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  intro i hi w hw
  have bound : i < 19 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 41513590964 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76445

theorem PEqualNP.Outside.L_meta_76445 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41513590964 (6 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_76445 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
