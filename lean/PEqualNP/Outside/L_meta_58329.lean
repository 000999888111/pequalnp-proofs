import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58329

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.not, [7]⟩,
      ⟨GateOp.or, [4, 8]⟩,
      ⟨GateOp.or, [3, 10]⟩,
      ⟨GateOp.and, [6, 10]⟩,
      ⟨GateOp.not, [12]⟩,
      ⟨GateOp.and, [6, 13]⟩,
      ⟨GateOp.and, [9, 13]⟩,
      ⟨GateOp.and, [11, 15]⟩,
      ⟨GateOp.or, [8, 16]⟩,
      ⟨GateOp.or, [14, 17]⟩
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

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910142 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_58329

theorem PEqualNP.Outside.L_meta_58329 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910142 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_58329.ckt, PEqualNP.Outside.L_meta_58329.fan, by decide, PEqualNP.Outside.L_meta_58329.ev⟩
