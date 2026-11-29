import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_62964_aux

def witness : Circuit :=
  ⟨[⟨.or, [8, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [15, 5]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [18, 19]⟩], 20⟩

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

end PEqualNP.Outside.L_meta_62964_aux

open PEqualNP.Outside.L_meta_62964_aux in
theorem PEqualNP.Outside.L_meta_62964 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11767873 (5 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
