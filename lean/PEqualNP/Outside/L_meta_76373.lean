import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76373_aux

def witness : Circuit :=
  ⟨[⟨.and, [5, 6]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [17, 8]⟩, ⟨.or, [18, 7]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [21, 0]⟩, ⟨.and, [12, 19]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [23, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_76373_aux

open PEqualNP.Outside.L_meta_76373_aux in
theorem PEqualNP.Outside.L_meta_76373 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8400896020 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
