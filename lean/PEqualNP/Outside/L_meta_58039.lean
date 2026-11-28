import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58039_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_58039_aux

theorem PEqualNP.Outside.L_meta_58039 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214970 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58039_aux.ckt, PEqualNP.Outside.L_meta_58039_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
