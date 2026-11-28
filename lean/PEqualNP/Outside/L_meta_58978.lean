import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58978_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58978_aux

theorem PEqualNP.Outside.L_meta_58978 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6491318 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58978_aux.ckt, PEqualNP.Outside.L_meta_58978_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
