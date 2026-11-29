import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58315

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- A circuit found by an exact search; right on all 21 inputs of the statement.
def circ : Circuit := ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [12, 17]⟩], 18⟩

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

def shapeB (C : Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : Circuit} (h : shapeB C = true) : FanInTwo C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [okOp]

theorem fits : FanInTwo circ := shapeB_sound (by decide)

theorem small : circ.size ≤ 13 := by decide

theorem right : ∀ i j : Fin 6, circ.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877368 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58315

theorem PEqualNP.Outside.L_meta_58315 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877368 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_58315.circ, PEqualNP.Outside.L_meta_58315.fits, PEqualNP.Outside.L_meta_58315.small, PEqualNP.Outside.L_meta_58315.right⟩
