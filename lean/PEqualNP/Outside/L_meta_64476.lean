import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64476

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [1, 7]⟩
      , ⟨GateOp.or, [2, 6]⟩
      , ⟨GateOp.or, [5, 9]⟩
      , ⟨GateOp.or, [0, 10]⟩
      , ⟨GateOp.or, [3, 5]⟩
      , ⟨GateOp.or, [6, 8]⟩
      , ⟨GateOp.or, [13, 15]⟩
      , ⟨GateOp.and, [14, 16]⟩
      , ⟨GateOp.and, [10, 11]⟩
      , ⟨GateOp.and, [4, 12]⟩
      , ⟨GateOp.or, [17, 18]⟩
      , ⟨GateOp.or, [19, 20]⟩ ]
    output := 21 }

lemma mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  decide +kernel

lemma sizeLe : witness.size ≤ 12 := by
  decide +kernel

lemma repr :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18288737 (5 * i.val + j.val))
      witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_64476

theorem PEqualNP.Outside.L_meta_64476 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18288737 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64476.witness,
    PEqualNP.Outside.L_meta_64476.mono,
    PEqualNP.Outside.L_meta_64476.readsBack,
    PEqualNP.Outside.L_meta_64476.sizeLe,
    PEqualNP.Outside.L_meta_64476.repr⟩
