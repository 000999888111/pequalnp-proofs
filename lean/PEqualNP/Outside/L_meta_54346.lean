import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54346

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [6, 13]⟩,
    ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main_aux : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (290426 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_54346

theorem PEqualNP.Outside.L_meta_54346 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (290426 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  PEqualNP.Outside.L_meta_54346.main_aux
