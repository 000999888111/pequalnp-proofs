import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66762

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 4]⟩
      , ⟨GateOp.or, [6, 8]⟩
      , ⟨GateOp.or, [10, 11]⟩
      , ⟨GateOp.or, [13, 9]⟩
      , ⟨GateOp.and, [0, 15]⟩
      , ⟨GateOp.or, [6, 9]⟩
      , ⟨GateOp.or, [17, 14]⟩
      , ⟨GateOp.and, [1, 18]⟩
      , ⟨GateOp.or, [13, 14]⟩
      , ⟨GateOp.and, [12, 20]⟩
      , ⟨GateOp.or, [8, 9]⟩
      , ⟨GateOp.or, [7, 11]⟩
      , ⟨GateOp.or, [22, 23]⟩
      , ⟨GateOp.and, [3, 24]⟩
      , ⟨GateOp.or, [13, 7]⟩
      , ⟨GateOp.and, [5, 26]⟩
      , ⟨GateOp.or, [16, 19]⟩
      , ⟨GateOp.or, [28, 21]⟩
      , ⟨GateOp.or, [29, 25]⟩
      , ⟨GateOp.or, [30, 27]⟩ ]
    output := 31 }

lemma mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide

lemma sizeLe : witness.size ≤ 22 := by
  decide

lemma repr :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8417664589 (6 * i.val + j.val))
      witness := by
  decide

end PEqualNP.Outside.L_meta_66762

theorem PEqualNP.Outside.L_meta_66762 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8417664589 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66762.witness,
    PEqualNP.Outside.L_meta_66762.mono,
    PEqualNP.Outside.L_meta_66762.readsBack,
    PEqualNP.Outside.L_meta_66762.sizeLe,
    PEqualNP.Outside.L_meta_66762.repr⟩
