import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58829_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [14, 19]⟩], 20⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58829_aux

theorem PEqualNP.Outside.L_meta_58829 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114858 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58829_aux.ckt, PEqualNP.Outside.L_meta_58829_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
