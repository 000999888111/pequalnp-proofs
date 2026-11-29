import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61760

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 6]⟩
      , ⟨GateOp.or, [0, 7]⟩
      , ⟨GateOp.or, [4, 5]⟩
      , ⟨GateOp.or, [1, 11]⟩
      , ⟨GateOp.or, [3, 10]⟩
      , ⟨GateOp.and, [12, 14]⟩
      , ⟨GateOp.or, [13, 15]⟩
      , ⟨GateOp.or, [12, 14]⟩
      , ⟨GateOp.and, [16, 17]⟩ ]
    output := 18 }

lemma mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide

lemma sizeLe : witness.size ≤ 9 := by
  decide

lemma repr :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6460515 (5 * i.val + j.val))
      witness := by
  decide

end PEqualNP.Outside.L_meta_61760

theorem PEqualNP.Outside.L_meta_61760 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6460515 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_61760.witness,
    PEqualNP.Outside.L_meta_61760.mono,
    PEqualNP.Outside.L_meta_61760.readsBack,
    PEqualNP.Outside.L_meta_61760.sizeLe,
    PEqualNP.Outside.L_meta_61760.repr⟩
