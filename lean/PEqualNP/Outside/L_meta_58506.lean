import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58506

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 3]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.and, [2, 4]⟩,
      ⟨GateOp.and, [1, 5]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [1, 6]⟩,
      ⟨GateOp.and, [0, 10]⟩,
      ⟨GateOp.and, [2, 11]⟩,
      ⟨GateOp.or, [10, 13]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.or, [12, 16]⟩,
      ⟨GateOp.or, [8, 17]⟩,
      ⟨GateOp.or, [9, 18]⟩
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

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181808 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58506

theorem PEqualNP.Outside.L_meta_58506 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181808 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58506.ckt, PEqualNP.Outside.L_meta_58506.fan, by decide, PEqualNP.Outside.L_meta_58506.ev⟩
