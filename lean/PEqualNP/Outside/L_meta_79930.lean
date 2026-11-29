import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_79930_aux

def witness : Circuit :=
  ⟨[⟨.or, [6, 0]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [16, 6]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [21, 5]⟩, ⟨.or, [24, 7]⟩, ⟨.and, [25, 20]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 22]⟩, ⟨.and, [15, 2]⟩, ⟨.and, [30, 26]⟩, ⟨.or, [27, 32]⟩], 33⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem fit : PEqualNP.MetaComplexity.Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_79930_aux

open PEqualNP.Outside.L_meta_79930_aux in
theorem PEqualNP.Outside.L_meta_79930 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63628040050 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
