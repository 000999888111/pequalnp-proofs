import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58341

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_58341

theorem PEqualNP.Outside.L_meta_58341 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277008317 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58341.witness, PEqualNP.Outside.L_meta_58341.witnessFit, by decide, by decide +kernel⟩
