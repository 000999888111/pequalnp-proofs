import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67490

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [20, 22]⟩,
    ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.and, [21, 24]⟩, ⟨GateOp.or, [15, 23]⟩, ⟨GateOp.and, [11, 14]⟩,
    ⟨GateOp.or, [2, 25]⟩, ⟨GateOp.or, [9, 28]⟩, ⟨GateOp.and, [26, 29]⟩, ⟨GateOp.or, [27, 30]⟩], 31⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26070513456 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67490

theorem PEqualNP.Outside.L_meta_67490 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26070513456 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67490.main_aux
