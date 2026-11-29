import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57647

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 3]⟩,
      ⟨GateOp.or, [2, 5]⟩,
      ⟨GateOp.and, [1, 7]⟩,
      ⟨GateOp.or, [0, 8]⟩,
      ⟨GateOp.and, [2, 9]⟩,
      ⟨GateOp.or, [4, 9]⟩,
      ⟨GateOp.and, [5, 9]⟩,
      ⟨GateOp.and, [6, 11]⟩,
      ⟨GateOp.or, [10, 13]⟩,
      ⟨GateOp.or, [5, 14]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.or, [12, 16]⟩
    ],
    output := 17 }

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

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650033 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57647

theorem PEqualNP.Outside.L_meta_57647 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650033 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57647.ckt, PEqualNP.Outside.L_meta_57647.fan, by decide, PEqualNP.Outside.L_meta_57647.ev⟩
