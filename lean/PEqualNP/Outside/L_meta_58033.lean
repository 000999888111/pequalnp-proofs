import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58033_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58033_aux

theorem PEqualNP.Outside.L_meta_58033 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2213562 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58033_aux.ckt, PEqualNP.Outside.L_meta_58033_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
