import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80916

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [9, 10]⟩,
     ⟨.or, [11, 12]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.or, [11, 14]⟩,
     ⟨.or, [9, 14]⟩,
     ⟨.or, [8, 13]⟩,
     ⟨.or, [6, 12]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.or, [6, 19]⟩,
     ⟨.and, [0, 17]⟩,
     ⟨.and, [1, 15]⟩,
     ⟨.and, [2, 18]⟩,
     ⟨.and, [3, 16]⟩,
     ⟨.and, [4, 13]⟩,
     ⟨.and, [5, 20]⟩,
     ⟨.or, [21, 22]⟩,
     ⟨.or, [23, 27]⟩,
     ⟨.or, [24, 28]⟩,
     ⟨.or, [25, 29]⟩,
     ⟨.or, [26, 30]⟩], 31⟩

lemma witnessLegal : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 12 witness := by
  have finite : ∀ i : Fin witness.gates.length, ∀ w ∈ (NestedCover.gateAt witness i.val).inputs,
      w < 12 + i.val := by decide +kernel
  intro i hi w hw
  exact finite ⟨i, hi⟩ w hw

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
      Nat.testBit 23491877308 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80916

theorem PEqualNP.Outside.L_meta_80916 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23491877308 (6 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_80916 in
  exact ⟨witness, witnessLegal, witnessReadsBack, by decide, witnessCorrect⟩
