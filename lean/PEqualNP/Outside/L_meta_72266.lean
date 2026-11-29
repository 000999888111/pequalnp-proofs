import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72266

open PEqualNP.CircuitLowerBounds

def witnessC : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [10, 2]⟩,
      ⟨GateOp.and, [11, 9]⟩,
      ⟨GateOp.or, [10, 3]⟩,
      ⟨GateOp.and, [13, 7]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.and, [15, 8]⟩,
      ⟨GateOp.and, [0, 5]⟩,
      ⟨GateOp.and, [4, 6]⟩,
      ⟨GateOp.or, [12, 14]⟩,
      ⟨GateOp.or, [16, 17]⟩,
      ⟨GateOp.or, [18, 19]⟩,
      ⟨GateOp.or, [20, 21]⟩,
      ⟨GateOp.not, [22]⟩
    ]
    output := 23 }

lemma witness_fanin : PEqualNP.MetaComplexity.FanInTwo witnessC := by
  intro g hg
  simp only [witnessC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma witness_readsback : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witnessC := by
  decide

lemma witness_size : witnessC.size ≤ 18 := by
  decide

lemma witness_rep :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658410 (5 * i.val + j.val)) witnessC := by
  decide

end PEqualNP.Outside.L_meta_72266

theorem PEqualNP.Outside.L_meta_72266 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658410 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72266.witnessC,
   PEqualNP.Outside.L_meta_72266.witness_fanin,
   PEqualNP.Outside.L_meta_72266.witness_readsback,
   PEqualNP.Outside.L_meta_72266.witness_size,
   PEqualNP.Outside.L_meta_72266.witness_rep⟩
