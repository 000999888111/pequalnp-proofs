import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80930_aux

def witness : Circuit :=
  ⟨[⟨.or, [5, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [6, 21]⟩, ⟨.or, [23, 10]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [21, 14]⟩, ⟨.and, [25, 27]⟩, ⟨.and, [26, 19]⟩, ⟨.or, [16, 23]⟩, ⟨.or, [28, 29]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_80930_aux

open PEqualNP.Outside.L_meta_80930_aux in
theorem PEqualNP.Outside.L_meta_80930 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6319189588 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
