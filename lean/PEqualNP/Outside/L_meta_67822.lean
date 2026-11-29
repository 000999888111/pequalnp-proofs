import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67822

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.and, [12, 18]⟩,
    ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [6, 20]⟩,
    ⟨GateOp.or, [19, 22]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.and, [15, 24]⟩, ⟨GateOp.or, [16, 25]⟩,
    ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [27, 28]⟩, ⟨GateOp.and, [22, 25]⟩, ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [30, 31]⟩, ⟨GateOp.or, [20, 32]⟩, ⟨GateOp.or, [21, 29]⟩, ⟨GateOp.or, [33, 34]⟩,
    ⟨GateOp.or, [26, 35]⟩], 36⟩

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
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33441873833 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67822

theorem PEqualNP.Outside.L_meta_67822 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33441873833 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67822.main_aux
