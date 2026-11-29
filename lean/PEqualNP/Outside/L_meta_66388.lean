import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_66388_aux

def witness : Circuit :=
  ⟨[⟨.or, [10, 11]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [6, 6]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [17, 1]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [4, 21]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [25, 21]⟩, ⟨.or, [13, 22]⟩, ⟨.and, [20, 23]⟩, ⟨.and, [27, 8]⟩, ⟨.or, [28, 26]⟩, ⟨.or, [29, 30]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_66388_aux

open PEqualNP.Outside.L_meta_66388_aux in
theorem PEqualNP.Outside.L_meta_66388 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39661399151 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
