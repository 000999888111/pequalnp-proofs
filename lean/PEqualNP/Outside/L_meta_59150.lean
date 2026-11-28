import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59150_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit := ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.and, [19, 20]⟩], 21⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) && Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.L_meta_59150_aux

theorem PEqualNP.Outside.L_meta_59150 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409396 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_59150_aux.ckt, PEqualNP.Outside.L_meta_59150_aux.okB_sound _ (by decide +kernel), by decide +kernel, by decide +kernel⟩
