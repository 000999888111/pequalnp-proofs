import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58634

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [6, 16]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.or, [14, 18]⟩], 19⟩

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

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442045 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨wit, fanInTwoB_sound wit (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58634

theorem PEqualNP.Outside.L_meta_58634 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442045 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58634.main_aux
