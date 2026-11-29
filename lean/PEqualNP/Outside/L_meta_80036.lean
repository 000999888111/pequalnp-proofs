import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80036

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [1, 17]⟩, ⟨GateOp.or, [5, 21]⟩, ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [19, 24]⟩, ⟨GateOp.or, [22, 25]⟩, ⟨GateOp.or, [13, 20]⟩,
    ⟨GateOp.and, [23, 26]⟩, ⟨GateOp.or, [15, 27]⟩, ⟨GateOp.and, [22, 29]⟩, ⟨GateOp.or, [28, 30]⟩,
    ⟨GateOp.and, [18, 27]⟩, ⟨GateOp.or, [31, 32]⟩], 33⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63572976724 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80036

theorem PEqualNP.Outside.L_meta_80036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63572976724 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80036.main_aux
