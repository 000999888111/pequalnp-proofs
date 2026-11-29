import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67068

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [9, 16]⟩,
    ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [1, 18]⟩, ⟨GateOp.or, [19, 22]⟩,
    ⟨GateOp.or, [11, 23]⟩, ⟨GateOp.or, [8, 21]⟩, ⟨GateOp.or, [7, 24]⟩, ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [23, 28]⟩, ⟨GateOp.or, [20, 29]⟩, ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.and, [26, 30]⟩, ⟨GateOp.or, [10, 32]⟩, ⟨GateOp.or, [20, 27]⟩, ⟨GateOp.and, [13, 25]⟩,
    ⟨GateOp.or, [33, 35]⟩, ⟨GateOp.or, [25, 31]⟩, ⟨GateOp.or, [34, 37]⟩, ⟨GateOp.and, [36, 38]⟩], 39⟩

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
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67040159181 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67068

theorem PEqualNP.Outside.L_meta_67068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67040159181 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67068.main_aux
