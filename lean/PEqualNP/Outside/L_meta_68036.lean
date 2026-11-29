import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68036

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [7, 18]⟩,
    ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [17, 20]⟩, ⟨GateOp.or, [9, 22]⟩,
    ⟨GateOp.or, [7, 21]⟩, ⟨GateOp.or, [2, 24]⟩, ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.and, [16, 26]⟩,
    ⟨GateOp.and, [19, 27]⟩, ⟨GateOp.or, [8, 23]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.or, [1, 18]⟩,
    ⟨GateOp.or, [27, 31]⟩, ⟨GateOp.and, [30, 32]⟩], 33⟩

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
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50189556511 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68036

theorem PEqualNP.Outside.L_meta_68036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50189556511 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68036.main_aux
