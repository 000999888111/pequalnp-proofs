import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_64732_aux

def witness : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [10, 18]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [20, 5]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [23, 22]⟩], 24⟩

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

theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_64732_aux

open PEqualNP.Outside.L_meta_64732_aux in
theorem PEqualNP.Outside.L_meta_64732 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324578 (5 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
