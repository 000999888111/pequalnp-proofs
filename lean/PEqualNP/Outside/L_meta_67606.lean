import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67606

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 5]⟩
      , ⟨GateOp.and, [12, 6]⟩
      , ⟨GateOp.and, [5, 7]⟩
      , ⟨GateOp.or, [1, 4]⟩
      , ⟨GateOp.and, [15, 8]⟩
      , ⟨GateOp.or, [15, 5]⟩
      , ⟨GateOp.and, [17, 9]⟩
      , ⟨GateOp.or, [1, 3]⟩
      , ⟨GateOp.or, [12, 19]⟩
      , ⟨GateOp.and, [20, 10]⟩
      , ⟨GateOp.or, [2, 3]⟩
      , ⟨GateOp.or, [22, 4]⟩
      , ⟨GateOp.and, [23, 11]⟩
      , ⟨GateOp.or, [13, 14]⟩
      , ⟨GateOp.or, [25, 16]⟩
      , ⟨GateOp.or, [26, 18]⟩
      , ⟨GateOp.or, [27, 21]⟩
      , ⟨GateOp.or, [28, 24]⟩ ]
    output := 29 }

lemma mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide +kernel

lemma sizeLe : witness.size ≤ 19 := by
  decide +kernel

lemma repr :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29741942545 (6 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_67606

theorem PEqualNP.Outside.L_meta_67606 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29741942545 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67606.witness,
    PEqualNP.Outside.L_meta_67606.mono,
    PEqualNP.Outside.L_meta_67606.readsBack,
    PEqualNP.Outside.L_meta_67606.sizeLe,
    PEqualNP.Outside.L_meta_67606.repr⟩
