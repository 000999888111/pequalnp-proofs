import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139166

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.and, [16, 14]⟩], 17⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem fit : PEqualNP.MetaComplexity.FanInTwo wit := by
  have legal : wit.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_139166

theorem PEqualNP.Outside.L_meta_139166 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4995846579962302208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_meta_139166.wit, PEqualNP.Outside.L_meta_139166.fit, by decide, by decide +kernel⟩
