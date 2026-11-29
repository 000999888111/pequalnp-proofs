import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73033_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [14, 14]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [17, 0]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [26, 25]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_73033_aux

open PEqualNP.Outside.L_meta_73033_aux in
theorem PEqualNP.Outside.L_meta_73033 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658278 (5 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
