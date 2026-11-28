import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58213

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.not, [17]⟩], 18⟩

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

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551087 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨wit, fanInTwoB_sound wit (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58213

theorem PEqualNP.Outside.L_meta_58213 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551087 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58213.main_aux
