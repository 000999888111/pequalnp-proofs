import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_68936_aux

def witness : Circuit :=
  ⟨[⟨.or, [6, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [17, 20]⟩, ⟨.and, [5, 22]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [26, 25]⟩, ⟨.and, [19, 15]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [24, 28]⟩, ⟨.or, [27, 30]⟩, ⟨.and, [10, 18]⟩, ⟨.and, [22, 0]⟩, ⟨.or, [29, 31]⟩], 34⟩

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

end PEqualNP.Outside.L_meta_68936_aux

open PEqualNP.Outside.L_meta_68936_aux in
theorem PEqualNP.Outside.L_meta_68936 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37037620324 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
