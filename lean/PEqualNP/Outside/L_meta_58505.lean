import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58505

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.not, [1]⟩,
      ⟨GateOp.not, [2]⟩,
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.and, [5, 6]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [6, 7]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.and, [11, 13]⟩,
      ⟨GateOp.or, [10, 15]⟩,
      ⟨GateOp.not, [16]⟩,
      ⟨GateOp.and, [12, 17]⟩,
      ⟨GateOp.or, [14, 18]⟩
    ],
    output := 19 }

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

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181804 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58505

theorem PEqualNP.Outside.L_meta_58505 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181804 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58505.ckt, PEqualNP.Outside.L_meta_58505.fan, by decide, PEqualNP.Outside.L_meta_58505.ev⟩
