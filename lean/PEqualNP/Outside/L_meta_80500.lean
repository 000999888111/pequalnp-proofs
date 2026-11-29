import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80500

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [13, 14]⟩,
    ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [15, 24]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.and, [17, 26]⟩, ⟨GateOp.or, [25, 27]⟩, ⟨GateOp.or, [23, 29]⟩, ⟨GateOp.or, [28, 30]⟩], 31⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80500

theorem PEqualNP.Outside.L_meta_80500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80500.main_aux
