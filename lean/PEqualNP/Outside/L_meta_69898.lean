import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_69898_aux

def witness : Circuit :=
  ⟨[⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 10]⟩], 18⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem rep : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8655969 (5 * i.val + j.val)) witness := by decide +kernel

end PEqualNP.Outside.L_meta_69898_aux

open PEqualNP.Outside.L_meta_69898_aux in
theorem PEqualNP.Outside.L_meta_69898 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8655969 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, back, by decide, rep⟩
