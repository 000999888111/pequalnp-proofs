import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57467_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [16, 9]⟩], 17⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344503 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_57467_aux

theorem PEqualNP.Outside.L_meta_57467 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4344503 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_57467_aux.main
