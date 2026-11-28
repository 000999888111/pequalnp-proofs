import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58570_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58570_aux

theorem PEqualNP.Outside.L_meta_58570 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313658 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58570_aux.ckt, PEqualNP.Outside.L_meta_58570_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
