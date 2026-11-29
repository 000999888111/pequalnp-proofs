import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58483_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58483_aux

theorem PEqualNP.Outside.L_meta_58483 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180903 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58483_aux.ckt, PEqualNP.Outside.L_meta_58483_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
