import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59267

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 18]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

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

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182332 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨wit, fanInTwoB_sound wit (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_59267

theorem PEqualNP.Outside.L_meta_59267 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182332 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_59267.main_aux
