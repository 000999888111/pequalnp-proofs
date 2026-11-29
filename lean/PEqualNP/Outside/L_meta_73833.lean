import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73833

open PEqualNP.CircuitLowerBounds

def witnessC : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [10, 4]⟩,
      ⟨GateOp.and, [6, 11]⟩,
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [13, 4]⟩,
      ⟨GateOp.and, [7, 14]⟩,
      ⟨GateOp.and, [8, 10]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.and, [9, 17]⟩,
      ⟨GateOp.or, [5, 12]⟩,
      ⟨GateOp.or, [19, 15]⟩,
      ⟨GateOp.or, [20, 16]⟩,
      ⟨GateOp.or, [21, 18]⟩
    ]
    output := 22 }

lemma witness_fanin : PEqualNP.MetaComplexity.Monotone2 witnessC := by
  intro g hg
  simp only [witnessC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma witness_readsback : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witnessC := by
  decide

lemma witness_size : witnessC.size ≤ 13 := by
  decide

lemma witness_rep :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690021 (5 * i.val + j.val)) witnessC := by
  decide

end PEqualNP.Outside.L_meta_73833

theorem PEqualNP.Outside.L_meta_73833 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690021 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73833.witnessC,
   PEqualNP.Outside.L_meta_73833.witness_fanin,
   PEqualNP.Outside.L_meta_73833.witness_readsback,
   PEqualNP.Outside.L_meta_73833.witness_size,
   PEqualNP.Outside.L_meta_73833.witness_rep⟩
