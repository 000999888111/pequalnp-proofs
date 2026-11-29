import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58085_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58085_aux

theorem PEqualNP.Outside.L_meta_58085 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311740 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58085_aux.ckt, PEqualNP.Outside.L_meta_58085_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
