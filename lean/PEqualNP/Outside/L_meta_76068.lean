import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76068

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [13, 19]⟩,
    ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [16, 22]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.or, [6, 25]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [23, 29]⟩,
    ⟨GateOp.and, [28, 31]⟩, ⟨GateOp.or, [30, 32]⟩], 33⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76068

theorem PEqualNP.Outside.L_meta_76068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76068.main_aux
