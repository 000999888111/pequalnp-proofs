import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67920

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [9, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [18, 20]⟩,
    ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.or, [2, 22]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [11, 24]⟩, ⟨GateOp.or, [23, 28]⟩, ⟨GateOp.and, [17, 24]⟩, ⟨GateOp.or, [6, 30]⟩,
    ⟨GateOp.or, [27, 31]⟩, ⟨GateOp.and, [29, 32]⟩], 33⟩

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

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11968424409 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67920

theorem PEqualNP.Outside.L_meta_67920 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11968424409 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67920.main_aux
