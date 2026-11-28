import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58998

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [1, 14]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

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

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583974 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨wit, fanInTwoB_sound wit (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58998

theorem PEqualNP.Outside.L_meta_58998 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583974 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58998.main_aux
