import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58310

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.not, [0]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.and, [6, 7]⟩,
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.and, [5, 11]⟩,
      ⟨GateOp.and, [8, 11]⟩,
      ⟨GateOp.or, [9, 12]⟩,
      ⟨GateOp.and, [8, 14]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.and, [16, 17]⟩
    ],
    output := 18 }

def fanB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanB_sound (C : Circuit) (h : fanB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem fan : FanInTwo ckt :=
  fanB_sound ckt (by decide +kernel)

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876856 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58310

theorem PEqualNP.Outside.L_meta_58310 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274876856 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58310.ckt, PEqualNP.Outside.L_meta_58310.fan, by decide, PEqualNP.Outside.L_meta_58310.ev⟩
