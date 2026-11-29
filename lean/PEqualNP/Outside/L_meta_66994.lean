import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_66994_aux

def witness : Circuit :=
  ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [10, 17]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [9, 22]⟩, ⟨.and, [21, 27]⟩, ⟨.and, [24, 28]⟩, ⟨.and, [18, 27]⟩, ⟨.or, [29, 30]⟩], 32⟩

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

end PEqualNP.Outside.L_meta_66994_aux

open PEqualNP.Outside.L_meta_66994_aux in
theorem PEqualNP.Outside.L_meta_66994 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31847744207 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
