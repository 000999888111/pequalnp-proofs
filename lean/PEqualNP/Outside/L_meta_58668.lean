import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58668

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- A circuit found by an exact search; right on all 21 inputs of the statement.
def circ : Circuit := ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [10, 18]⟩], 19⟩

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

theorem small : circ.size ≤ 14 := by decide

theorem right : ∀ i j : Fin 6, circ.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549948 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58668

theorem PEqualNP.Outside.L_meta_58668 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270549948 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_58668.circ, PEqualNP.Outside.L_meta_58668.fits, PEqualNP.Outside.L_meta_58668.small, PEqualNP.Outside.L_meta_58668.right⟩
